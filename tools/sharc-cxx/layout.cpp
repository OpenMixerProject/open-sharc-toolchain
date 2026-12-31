// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/TargetInfo.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/FrontendPluginRegistry.h>
#include <clang/Lex/Preprocessor.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Plugins/PassPlugin.h>
#include <map>

// Use four LLVM bytes per normal word, including bool fields and short arrays.
// Install before the main consumer computes any C++ record layouts.
namespace {
// The driver feeds Clang one preprocessed file. Look up the mode at the
// definition, not the most recently lexed token (which can be lookahead).
enum class Mode { Default, Space, Speed };
using Modes = std::map<unsigned, Mode>;
class Optimize : public clang::PragmaHandler {
    Modes &modes;
    Mode mode;
  public:
    // TRLC-LINKS: REQ-TC-1641
    Optimize(llvm::StringRef name, Modes &modes, Mode mode)
        : PragmaHandler(name), modes(modes), mode(mode) {}
    // TRLC-LINKS: REQ-TC-1641
    void HandlePragma(clang::Preprocessor &pp, clang::PragmaIntroducer intro, clang::Token &) override {
        modes[pp.getSourceManager().getFileOffset(intro.Loc)] = mode;
    }
};

// Preserve native address operations before Clang can fold byte offsets.
class WordCheck : public clang::ASTConsumer, public clang::RecursiveASTVisitor<WordCheck> {
    clang::ASTContext &ctx;
    clang::DiagnosticsEngine &diags;
    Modes modes;
    clang::FunctionDecl *wordPointer = nullptr;
    clang::FunctionDecl *wordAddress = nullptr;

    // TRLC-LINKS: REQ-TC-1641
    clang::Expr *call(clang::FunctionDecl *f, clang::Expr *arg) {
        auto loc = arg->getExprLoc();
        auto *ref = new (ctx) clang::DeclRefExpr(ctx, f, false, f->getType(), clang::VK_LValue, loc);
        auto *fn = clang::ImplicitCastExpr::Create(ctx, ctx.getPointerType(f->getType()),
            clang::CK_FunctionToPointerDecay, ref, nullptr, clang::VK_PRValue, {});
        return clang::CallExpr::Create(ctx, fn, {arg}, f->getReturnType(), clang::VK_PRValue, loc, {});
    }

  public:
    // TRLC-LINKS: REQ-TC-1641
    explicit WordCheck(clang::CompilerInstance &ci) : ctx(ci.getASTContext()), diags(ci.getDiagnostics()) {
        auto &pp = ci.getPreprocessor();
        pp.AddPragmaHandler(new Optimize("optimize_for_space", modes, Mode::Space));
        pp.AddPragmaHandler(new Optimize("optimize_for_speed", modes, Mode::Speed));
        pp.AddPragmaHandler(new Optimize("optimize_as_cmd_line", modes, Mode::Default));
    }
    // TRLC-LINKS: REQ-TC-1641
    bool shouldVisitTemplateInstantiations() const { return true; }
    // TRLC-LINKS: REQ-TC-1641
    bool HandleTopLevelDecl(clang::DeclGroupRef group) override {
        for (auto *decl : group)
            TraverseDecl(decl);
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitFunctionDecl(clang::FunctionDecl *f) {
        if (f->getIdentifier() && f->getName() == "__sharc_word_pointer")
            wordPointer = f;
        if (f->getIdentifier() && f->getName() == "__sharc_word_address")
            wordAddress = f;
        if (!modes.empty() && f->doesThisDeclarationHaveABody() && !f->isImplicit()) {
            auto &sm = ctx.getSourceManager();
            auto it = modes.upper_bound(sm.getFileOffset(f->getBeginLoc()));
            // A pragma inside a body cannot change the next definition.
            it = modes.erase(it, modes.upper_bound(sm.getFileOffset(f->getEndLoc())));
            if (it != modes.begin()) {
                Mode mode = std::prev(it)->second;
                if (mode == Mode::Space)
                    f->addAttr(clang::MinSizeAttr::CreateImplicit(ctx));
                if (mode == Mode::Speed)
                    f->addAttr(clang::HotAttr::CreateImplicit(ctx));
            }
        }
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitCallExpr(clang::CallExpr *e) {
        // An explicit T::operator new(n) already takes words. Hide its operand
        // from the adjustment for compiler-generated new expressions below.
        auto *fn = e->getDirectCallee();
        if (fn && fn->getOverloadedOperator() == clang::OO_New && fn->isCXXClassMember() &&
            e->getNumArgs() == 1 && !e->isValueDependent())
            e->setArg(0, call(wordPointer, e->getArg(0)));
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitUnaryExprOrTypeTraitExpr(clang::UnaryExprOrTypeTraitExpr *e) {
        auto ty = e->getTypeOfArgument();
        if (ty->isDependentType() || ty->isIncompleteType() || ty->isFunctionType())
            return true;
        auto layout = ctx.getTypeInfo(ty);
        if (layout.Width % 32 || layout.Align % 32)
            diags.Report(e->getExprLoc(), diags.getCustomDiagID(
                clang::DiagnosticsEngine::Error, "sharc-cxx: sub-word layout for %0 is unsupported")) << ty;
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitCastExpr(clang::CastExpr *e) {
        // Hide integer bases before Clang can fold ((int*)base)[1] to base+4.
        // The call is an identity in sharc-lower, after offsets become words.
        if (e->getCastKind() == clang::CK_IntegralToPointer && !e->isValueDependent() &&
            !e->getSubExpr()->isNullPointerConstant(ctx, clang::Expr::NPC_NeverValueDependent)) {
            auto *arg = clang::ImplicitCastExpr::Create(ctx, ctx.UnsignedIntTy, clang::CK_IntegralCast,
                e->getSubExpr(), nullptr, clang::VK_PRValue, {});
            e->setSubExpr(call(wordPointer, arg));
        }
        if (e->getCastKind() == clang::CK_PointerToIntegral && !e->isValueDependent() &&
            e->getSubExpr()->isEvaluatable(ctx)) {
            // Constant address expressions can fold before the LLVM pass runs.
            auto *addr = call(wordAddress, e->getSubExpr());
            e->setSubExpr(clang::ImplicitCastExpr::Create(ctx, ctx.UnsignedIntTy, clang::CK_IntegralCast,
                addr, nullptr, clang::VK_PRValue, {}));
            e->setCastKind(clang::CK_IntegralCast);
        }
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitBinaryOperator(clang::BinaryOperator *op) {
        if (op->getOpcode() != clang::BO_Sub || op->isValueDependent() ||
            !op->getLHS()->getType()->isPointerType() || !op->getRHS()->getType()->isPointerType())
            return true;
        auto ty = op->getLHS()->getType()->getPointeeType();
        auto bits = ctx.getTypeSize(ty);
        auto loc = op->getOperatorLoc();
        if (!bits || bits % 32) {
            diags.Report(loc, diags.getCustomDiagID(clang::DiagnosticsEngine::Error,
                "sharc-cxx: pointer difference requires whole-word elements"));
            return true;
        }
        // Constant expressions already count elements. Runtime subtraction must
        // divide the signed word distance by the stride, including padding.
        if (op->isCXX11ConstantExpr(ctx))
            return true;
        op->setLHS(call(wordAddress, op->getLHS()));
        op->setRHS(call(wordAddress, op->getRHS()));
        if (bits != 32) {
            op->setLHS(clang::BinaryOperator::Create(ctx, op->getLHS(), op->getRHS(), clang::BO_Sub,
                ctx.IntTy, clang::VK_PRValue, clang::OK_Ordinary, loc, {}));
            op->setOpcode(clang::BO_Div);
            op->setRHS(clang::IntegerLiteral::Create(ctx, llvm::APInt(32, bits / 32), ctx.IntTy, loc));
        }
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool TraverseGCCAsmStmt(clang::GCCAsmStmt *s) {
        // Only operands are C++ expressions. The template and constraints
        // aren't string objects in target memory.
        for (auto *operand : s->children())
            if (!TraverseStmt(operand))
                return false;
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitStringLiteral(clang::StringLiteral *s) {
        if (s->getCharByteWidth() != 4)
            diags.Report(
                s->getBeginLoc(),
                diags.getCustomDiagID(clang::DiagnosticsEngine::Error,
                                      "sharc-cxx: sub-word string storage is unsupported"));
        return true;
    }
};

class Layout : public clang::PluginASTAction {
    // TRLC-LINKS: REQ-TC-1641
    ActionType getActionType() override { return AddBeforeMainAction; }
    // TRLC-LINKS: REQ-TC-1641
    bool ParseArgs(const clang::CompilerInstance &, const std::vector<std::string> &) override {
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(clang::CompilerInstance &ci,
                                                          llvm::StringRef) override {
        auto &t = ci.getTarget();
        t.BoolWidth = t.BoolAlign = t.ShortWidth = t.ShortAlign = 32;
        t.DoubleWidth = t.DoubleAlign = t.LongDoubleWidth = t.LongDoubleAlign = 32;
        t.DoubleFormat = t.LongDoubleFormat = t.FloatFormat;
        return std::make_unique<WordCheck>(ci);
    }
};
clang::FrontendPluginRegistry::Add<Layout> plugin("sharc-layout", "SHARC scalar layout");

// Keep explicit word addresses opaque until sharc-lower converts GEPs. LLVM
// would otherwise fold (uintptr_t)(p+1) - (uintptr_t)p to a byte distance.
struct WordAddresses : llvm::RequiredPassInfoMixin<WordAddresses> {
    // TRLC-LINKS: REQ-TC-1641
    llvm::PreservedAnalyses run(llvm::Module &m, llvm::ModuleAnalysisManager &) {
        // Clang passes a constant octet size to the scalar class allocator.
        // Convert it before inlining loses the distinction from a user malloc.
        for (auto &f : m) {
            if (!f.getName().ends_with("nwEj") ||
                !llvm::demangle(f.getName()).ends_with("::operator new(unsigned int)"))
                continue;
            for (auto *user : f.users()) {
                auto *call = llvm::dyn_cast<llvm::CallInst>(user);
                if (!call || call->getCalledFunction() != &f)
                    continue;
                if (auto *size = llvm::dyn_cast<llvm::ConstantInt>(call->getArgOperand(0)))
                    call->setArgOperand(0, llvm::ConstantInt::get(size->getType(), (size->getZExtValue() + 3) / 4));
            }
        }
        for (auto &f : m)
            for (auto &i : llvm::make_early_inc_range(llvm::instructions(f))) {
                auto *cast = llvm::dyn_cast<llvm::PtrToIntInst>(&i);
                if (!cast)
                    continue;
                llvm::IRBuilder<> b(cast);
                auto address = m.getOrInsertFunction("__sharc_word_address", b.getInt32Ty(), b.getPtrTy());
                auto *word = b.CreateCall(address, cast->getPointerOperand());
                cast->replaceAllUsesWith(b.CreateZExtOrTrunc(word, cast->getType()));
                cast->eraseFromParent();
            }
        return llvm::PreservedAnalyses::none();
    }
};
} // namespace

// TRLC-LINKS: REQ-TC-1641
extern "C" llvm::PassPluginLibraryInfo llvmGetPassPluginInfo() {
    return {LLVM_PLUGIN_API_VERSION, "sharc-layout", LLVM_VERSION_STRING, [](llvm::PassBuilder &pb) {
        pb.registerPipelineStartEPCallback([](llvm::ModulePassManager &pm, llvm::OptimizationLevel) {
            pm.addPass(WordAddresses());
        });
    }};
}
