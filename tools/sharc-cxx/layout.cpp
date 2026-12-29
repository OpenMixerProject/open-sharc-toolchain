// SPDX-License-Identifier: GPL-3.0-or-later
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/TargetInfo.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/FrontendPluginRegistry.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Plugins/PassPlugin.h>

// Use four LLVM bytes per normal word, including bool fields and short arrays.
// Install before the main consumer computes any C++ record layouts.
namespace {
// After LLVM folds pointer arithmetic, byte differences cannot be distinguished
// from explicit integer arithmetic on native addresses. Diagnose at source level.
class WordCheck : public clang::ASTConsumer, public clang::RecursiveASTVisitor<WordCheck> {
    clang::ASTContext &ctx;
    clang::DiagnosticsEngine &diags;
    clang::FunctionDecl *wordPointer = nullptr;

  public:
    explicit WordCheck(clang::ASTContext &c) : ctx(c), diags(c.getDiagnostics()) {}
    bool shouldVisitTemplateInstantiations() const { return true; }
    bool HandleTopLevelDecl(clang::DeclGroupRef group) override {
        for (auto *decl : group)
            TraverseDecl(decl);
        return true;
    }
    bool VisitFunctionDecl(clang::FunctionDecl *f) {
        if (f->getIdentifier() && f->getName() == "__sharc_word_pointer")
            wordPointer = f;
        return true;
    }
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
    bool VisitCastExpr(clang::CastExpr *e) {
        // Hide integer bases before Clang can fold ((int*)base)[1] to base+4.
        // The call is an identity in sharc-lower, after offsets become words.
        if (e->getCastKind() == clang::CK_IntegralToPointer && !e->isValueDependent() &&
            !e->getSubExpr()->isNullPointerConstant(ctx, clang::Expr::NPC_NeverValueDependent)) {
            auto loc = e->getExprLoc();
            auto *ref = new (ctx) clang::DeclRefExpr(ctx, wordPointer, false, wordPointer->getType(),
                                                     clang::VK_LValue, loc);
            auto *fn = clang::ImplicitCastExpr::Create(ctx, ctx.getPointerType(wordPointer->getType()),
                clang::CK_FunctionToPointerDecay, ref, nullptr, clang::VK_PRValue, {});
            auto *arg = clang::ImplicitCastExpr::Create(ctx, ctx.UnsignedIntTy, clang::CK_IntegralCast,
                e->getSubExpr(), nullptr, clang::VK_PRValue, {});
            e->setSubExpr(clang::CallExpr::Create(ctx, fn, {arg}, ctx.UnsignedIntTy,
                                                 clang::VK_PRValue, loc, {}));
        }
        if (e->getCastKind() == clang::CK_PointerToIntegral && !e->isValueDependent() &&
            e->getSubExpr()->isEvaluatable(ctx))
            diags.Report(e->getExprLoc(), diags.getCustomDiagID(
                clang::DiagnosticsEngine::Error, "sharc-cxx: constant pointer to integer conversion is unsupported"));
        return true;
    }
    bool VisitBinaryOperator(clang::BinaryOperator *op) {
        if (op->getOpcode() == clang::BO_Sub && op->getLHS()->getType()->isPointerType() &&
            op->getRHS()->getType()->isPointerType())
            diags.Report(
                op->getOperatorLoc(),
                diags.getCustomDiagID(clang::DiagnosticsEngine::Error,
                                      "sharc-cxx: pointer difference requires native word layout"));
        return true;
    }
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
    ActionType getActionType() override { return AddBeforeMainAction; }
    bool ParseArgs(const clang::CompilerInstance &, const std::vector<std::string> &) override {
        return true;
    }
    std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(clang::CompilerInstance &ci,
                                                          llvm::StringRef) override {
        auto &t = ci.getTarget();
        t.BoolWidth = t.BoolAlign = t.ShortWidth = t.ShortAlign = 32;
        t.DoubleWidth = t.DoubleAlign = t.LongDoubleWidth = t.LongDoubleAlign = 32;
        t.DoubleFormat = t.LongDoubleFormat = t.FloatFormat;
        return std::make_unique<WordCheck>(ci.getASTContext());
    }
};
clang::FrontendPluginRegistry::Add<Layout> plugin("sharc-layout", "SHARC scalar layout");

// Keep explicit word addresses opaque until sharc-lower converts GEPs. LLVM
// would otherwise fold (uintptr_t)(p+1) - (uintptr_t)p to a byte distance.
struct WordAddresses : llvm::RequiredPassInfoMixin<WordAddresses> {
    llvm::PreservedAnalyses run(llvm::Module &m, llvm::ModuleAnalysisManager &) {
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

extern "C" llvm::PassPluginLibraryInfo llvmGetPassPluginInfo() {
    return {LLVM_PLUGIN_API_VERSION, "sharc-layout", LLVM_VERSION_STRING, [](llvm::PassBuilder &pb) {
        pb.registerPipelineStartEPCallback([](llvm::ModulePassManager &pm, llvm::OptimizationLevel) {
            pm.addPass(WordAddresses());
        });
    }};
}
