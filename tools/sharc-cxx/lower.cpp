// SPDX-License-Identifier: GPL-3.0-or-later
// Lower scalar Clang IR to sharc-cc's freestanding C subset. Addresses in the
// emitted program are always native word addresses, including vtable slots.
#include <iomanip>
#include <iostream>
#include <llvm/ADT/MapVector.h>
#include <llvm/Analysis/AliasAnalysis.h>
#include <llvm/Analysis/CFG.h>
#include <llvm/Analysis/CaptureTracking.h>
#include <llvm/Analysis/ScalarEvolutionExpressions.h>
#include <llvm/Analysis/ValueTracking.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/InlineAsm.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Operator.h>
#include <llvm/IR/PatternMatch.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/KnownBits.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Transforms/IPO/GlobalOpt.h>
#include <sstream>

using namespace llvm;
using std::string, std::to_string, std::cout;

namespace {
[[noreturn]] void unsupported(const Value *v) {
    errs() << "sharc-cxx: unsupported IR: " << *v << '\n';
    exit(1);
}

string type(Type *t, bool isSigned = false) {
    if (t->isVoidTy())
        return "void";
    if (t->isFloatTy())
        return "float";
    if (t->isIntegerTy(64))
        return isSigned ? "long long" : "unsigned long long";
    if (t->isPointerTy() || t->isIntegerTy(32) || t->isIntegerTy(1))
        return isSigned ? "int" : "unsigned";
    errs() << "sharc-cxx: unsupported type: " << *t << '\n';
    exit(1);
}

struct Lower {
    const DataLayout &dl;
    FunctionAnalysisManager &analyses;
    DenseMap<Value *, string> names;

    string name(Value *v) {
        if (auto *g = dyn_cast<GlobalValue>(v)) {
            string s = g->getName().str();
            for (auto &c : s)
                if (c == '.' || c == '$')
                    c = '_';
            return s;
        }
        if (!names.count(v))
            names[v] = "v" + to_string(names.size());
        return names[v];
    }

    string gep(GEPOperator *g) {
        SmallMapVector<Value *, APInt, 4> indexes;
        APInt offset(32, 0);
        if (!g->collectOffset(dl, 32, indexes, offset) || offset.getSExtValue() % 4)
            unsupported(g);
        if (indexes.empty() && isa<GlobalVariable>(g->getPointerOperand()))
            return "((unsigned)&" + name(g->getPointerOperand()) + "[" +
                   to_string(offset.getSExtValue() / 4) + "])";
        string s = "(" + val(g->getPointerOperand());
        if (!offset.isZero())
            s += "+(" + to_string(offset.getSExtValue() / 4) + ")";
        for (auto &[index, scale] : indexes) {
            using namespace PatternMatch;
            Value *base;
            uint64_t shift;
            auto n = scale.getSExtValue();
            if (n % 4 == 0)
                s += "+" + val(index) + "*" + to_string(n / 4) + "u";
            // Folding the arithmetic shift is valid only if the byte offset
            // did not wrap across the sign bit before conversion to words.
            else if (n == 1 && index->getType()->isIntegerTy(32) &&
                     match(index, m_NSWShl(m_Value(base), m_ConstantInt(shift))) && shift >= 2 && shift < 32)
                s += "+(" + val(base) + "<<" + to_string(shift - 2) + "u)";
            else if (scale.countr_zero() + computeKnownBits(index, dl).countMinTrailingZeros() >= 2)
                s += "+((int)(" + val(index) + "*" + to_string(n) + ")>>2)";
            else
                unsupported(g);
        }
        return s + ")";
    }

    string val(Value *v) {
        if (auto *cmp = dyn_cast<CmpInst>(v); cmp && cmp->hasOneUse())
            return "(" + compare(*cmp) + ")";
        if (auto *a = dyn_cast<GlobalAlias>(v))
            return val(a->getAliasee());
        if (isa<GlobalValue>(v))
            return "((unsigned)&" + name(v) + ")";
        if (auto *i = dyn_cast<ConstantInt>(v))
            return to_string(i->getZExtValue()) + (i->getBitWidth() == 64 ? "ull" : "u");
        if (auto *f = dyn_cast<ConstantFP>(v)) {
            std::ostringstream s;
            if (!f->getValueAPF().isFinite())
                return "cpp_float(" + to_string(f->getValueAPF().bitcastToAPInt().getZExtValue()) +
                       "u)";
            s << std::scientific << std::setprecision(9) << f->getValueAPF().convertToFloat()
              << 'f';
            return s.str();
        }
        if (isa<ConstantPointerNull, UndefValue>(v))
            return "0u";
        if (auto *c = dyn_cast<ConstantExpr>(v)) {
            if (auto *g = dyn_cast<GEPOperator>(c))
                return gep(g);
            if (c->isCast())
                return val(c->getOperand(0));
            unsupported(v);
        }
        if (isa<Constant>(v))
            unsupported(v);
        return name(v);
    }

    string compare(CmpInst &i) {
        auto a = val(i.getOperand(0)), b = val(i.getOperand(1));
        auto p = i.getPredicate();
        if (CmpInst::isSigned(p)) {
            auto cast = "(" + type(i.getOperand(0)->getType(), true) + ")";
            a = cast + a;
            b = cast + b;
        }
        using P = CmpInst;
        switch (p) {
        case P::ICMP_EQ:
        case P::FCMP_OEQ:
            return a + "==" + b;
        case P::ICMP_NE:
        case P::FCMP_UNE:
            return a + "!=" + b;
        case P::ICMP_ULT:
        case P::ICMP_SLT:
        case P::FCMP_OLT:
            return a + "<" + b;
        case P::ICMP_ULE:
        case P::ICMP_SLE:
        case P::FCMP_OLE:
            return a + "<=" + b;
        case P::ICMP_UGT:
        case P::ICMP_SGT:
        case P::FCMP_OGT:
            return a + ">" + b;
        case P::ICMP_UGE:
        case P::ICMP_SGE:
        case P::FCMP_OGE:
            return a + ">=" + b;
        case P::FCMP_ULT:
            return "!(" + a + ">=" + b + ")";
        case P::FCMP_ULE:
            return "!(" + a + ">" + b + ")";
        case P::FCMP_UGT:
            return "!(" + a + "<=" + b + ")";
        case P::FCMP_UGE:
            return "!(" + a + "<" + b + ")";
        case P::FCMP_ONE:
            return a + "<" + b + "||" + a + ">" + b;
        case P::FCMP_UEQ:
            return "!(" + a + "<" + b + "||" + a + ">" + b + ")";
        case P::FCMP_ORD:
            return a + "==" + a + "&&" + b + "==" + b;
        case P::FCMP_UNO:
            return a + "!=" + a + "||" + b + "!=" + b;
        default:
            unsupported(&i);
        }
    }

    string call(CallInst &c) {
        auto arg = [&](unsigned i) { return val(c.getArgOperand(i)); };
        string callee;
        if (auto *f = c.getCalledFunction()) {
            callee = name(f);
            switch (f->getIntrinsicID()) {
            case Intrinsic::not_intrinsic:
                break;
            case Intrinsic::assume:
            case Intrinsic::experimental_noalias_scope_decl:
                return "";
            case Intrinsic::lifetime_start:
            case Intrinsic::lifetime_end:
                return "";
            case Intrinsic::trap:
                return "for(;;){}";
            case Intrinsic::umin:
                return arg(0) + "<" + arg(1) + "?" + arg(0) + ":" + arg(1);
            case Intrinsic::umax:
                return arg(0) + ">" + arg(1) + "?" + arg(0) + ":" + arg(1);
            case Intrinsic::smin:
            case Intrinsic::smax:
                if (c.getType()->isIntegerTy(64)) {
                    auto op = f->getIntrinsicID() == Intrinsic::smin ? "<" : ">";
                    return "(long long)" + arg(0) + op + "(long long)" + arg(1) + "?" + arg(0) + ":" + arg(1);
                }
                return string(f->getIntrinsicID() == Intrinsic::smin ? "__builtin_min(" : "__builtin_max(") +
                       arg(0) + "," + arg(1) + ")";
            case Intrinsic::abs:
                if (!c.getType()->isIntegerTy(32))
                    unsupported(&c);
                return "(unsigned)__builtin_abs((int)" + arg(0) + ")";
            case Intrinsic::fabs:
                return "__builtin_fabsf(" + arg(0) + ")";
            case Intrinsic::memcpy:
            case Intrinsic::memmove:
            case Intrinsic::memset: {
                auto *m = cast<MemIntrinsic>(&c);
                if (m->isVolatile() ||
                    computeKnownBits(m->getLength(), dl).countMinTrailingZeros() < 2)
                    unsupported(&c);
                string op = isa<MemSetInst>(m)    ? "memset"
                            : isa<MemMoveInst>(m) ? "memmove"
                                                  : "memcpy";
                if (op == "memset" && arg(1) != "0u")
                    unsupported(&c);
                return op + "(" + arg(0) + "," + arg(1) + "," + arg(2) + "/4u)";
            }
            default:
                unsupported(&c);
            }
            if (f->isDeclaration()) {
                if (callee == "__sharc_word_address" || callee == "__sharc_word_pointer")
                    return arg(0);
                if (callee == "fminf" || callee == "fmaxf")
                    return "__builtin_" + callee.substr(0, 4) + "(" + arg(0) + "," + arg(1) + ")";
                if (callee == "fclipf")
                    return "__builtin_fclipf(" + arg(0) + "," + arg(1) + ")";
                if (callee == "fabsf" || callee == "fabs")
                    return "__builtin_fabsf(" + arg(0) + ")";
                if (callee == "sqrtf" || callee == "sqrt")
                    return "__builtin_sqrtf(" + arg(0) + ")";
                if (callee == "_ZnwjRKSt9nothrow_t" || callee == "_ZnajRKSt9nothrow_t")
                    return "malloc((" + arg(0) + "+3u)/4u)";
                if (callee == "_ZdlPv" || callee == "_ZdaPv" || callee == "_ZdlPvj" ||
                    callee == "_ZdaPvj")
                    return "free(" + arg(0) + ")";
            }
        } else {
            callee = "((" + type(c.getType()) + "(*) (";
            for (unsigned i = 0; i < c.arg_size(); ++i)
                callee += (i ? "," : "") + type(c.getArgOperand(i)->getType());
            callee += "))" + val(c.getCalledOperand()) + ")";
        }
        string s = callee + "(";
        for (unsigned i = 0; i < c.arg_size(); ++i)
            s += (i ? "," : "") + arg(i);
        return s + ")";
    }

    string expr(Instruction &i) {
        using I = Instruction;
        if (auto *c = dyn_cast<CallInst>(&i))
            return call(*c);
        if (auto *g = dyn_cast<GEPOperator>(&i))
            return gep(g);
        if (auto *c = dyn_cast<CmpInst>(&i))
            return compare(*c);
        auto a = val(i.getOperand(0));
        auto b = i.getNumOperands() > 1 ? val(i.getOperand(1)) : "";
        switch (i.getOpcode()) {
        case I::Load:
        case I::Store: {
            bool load = i.getOpcode() == I::Load;
            if (i.isAtomic())
                unsupported(&i);
            auto *valueType = load ? i.getType() : i.getOperand(0)->getType();
            auto cast = string("((") + (i.isVolatile() ? "volatile " : "") + type(valueType) + "*)";
            auto suffix = load ? "" : "=" + a;
            // Keep field offsets on the memory operation so the backend can
            // use DM(offset, Ix) rather than allocating a DAG register per field.
            auto *g = dyn_cast<GEPOperator>(i.getOperand(load ? 0 : 1));
            APInt offset(32, 0);
            if (g && !valueType->isIntegerTy(64) && g->accumulateConstantOffset(dl, offset) &&
                !offset.isZero() && offset.getSExtValue() % 4 == 0)
                return cast + val(g->getPointerOperand()) + ")[" + to_string(offset.getSExtValue() / 4) + "]" + suffix;
            return "*" + cast + (load ? a : b) + ")" + suffix;
        }
        case I::Select:
            return a + "?" + b + ":" + val(i.getOperand(2));
        case I::Add:
        case I::FAdd:
            return a + "+" + b;
        case I::Sub:
        case I::FSub:
            return a + " - " + b;
        case I::Mul:
        case I::FMul:
            return a + "*" + b;
        case I::FNeg:
            return "-(" + a + ")";
        case I::UDiv:
        case I::FDiv:
            return a + "/" + b;
        case I::SDiv:
        case I::SRem: {
            auto cast = "(" + type(i.getType(), true) + ")";
            return cast + a + (i.getOpcode() == I::SDiv ? "/" : "%") + cast + b;
        }
        case I::URem:
            return a + "%" + b;
        case I::And:
            return a + "&" + b;
        case I::Or:
            return a + "|" + b;
        case I::Xor:
            return a + "^" + b;
        case I::Shl:
            return a + "<<" + b;
        case I::LShr:
            return a + ">>" + b;
        case I::AShr:
            return "(" + type(i.getType(), true) + ")" + a + ">>" + b;
        case I::SExt:
            return i.getOperand(0)->getType()->isIntegerTy(1) ? "-(int)" + a : "(int)" + a;
        case I::Trunc:
            if (cast<TruncInst>(i).hasNoUnsignedWrap())
                return a;
            return i.getType()->isIntegerTy(1) ? a + "&1u" : "(unsigned)" + a;
        case I::ZExt:
        case I::IntToPtr:
        case I::PtrToInt:
        case I::Freeze:
            return a;
        case I::FPToUI:
        case I::FPToSI:
            return "(" + type(i.getType(), i.getOpcode() == I::FPToSI) + ")" + a;
        case I::UIToFP:
            return "(float)" + a;
        case I::SIToFP:
            return "(float)(" + type(i.getOperand(0)->getType(), true) + ")" + a;
        case I::BitCast:
            return (i.getType()->isFloatTy() ? "cpp_float(" : "cpp_bits(") + a + ")";
        default:
            unsupported(&i);
        }
    }

    // Fold the entry test and backedge of while (index < 0) index += length.
    // One conditional add handles the usual wrap; retain the retry for long delays.
    bool negativeWrap(CondBrInst &branch) {
        using namespace PatternMatch;
        auto *from = branch.getParent(), *body = branch.getSuccessor(0), *exit = branch.getSuccessor(1);
        auto *back = dyn_cast<CondBrInst>(body->getTerminator());
        if (!back || body == from || body == exit || body->size() != 4 ||
            back->getSuccessor(0) != body || back->getSuccessor(1) != exit ||
            llvm::range_size(exit->phis()) != 1)
            return false;
        auto *pos = dyn_cast<PHINode>(&body->front());
        auto &result = *exit->phis().begin();
        if (!pos || !pos->getType()->isIntegerTy(32) || pos->getNumIncomingValues() != 2 ||
            result.getNumIncomingValues() != 2 || !pos->hasOneUse())
            return false;
        Value *start = pos->getIncomingValueForBlock(from), *next = pos->getIncomingValueForBlock(body);
        Value *stride;
        CmpPredicate entryPred, backPred;
        if (result.getIncomingValueForBlock(from) != start || result.getIncomingValueForBlock(body) != next ||
            !match(branch.getCondition(), m_ICmp(entryPred, m_Specific(start), m_Zero())) ||
            !match(back->getCondition(), m_ICmp(backPred, m_Specific(next), m_Zero())) ||
            entryPred != ICmpInst::ICMP_SLT || backPred != ICmpInst::ICMP_SLT ||
            !match(next, m_NSWAdd(m_Value(stride), m_Specific(pos))) || !next->hasNUses(3) ||
            !back->getCondition()->hasOneUse())
            return false;
        cout << name(&result) << "=" << val(start) << ";\n"
             << "asm volatile(\"%0 = PASS %0; IF LT %0 = %0 + %1; IF LT JUMP (PC,-1);\" : \"+r\"("
             << name(&result) << ") : \"r\"(" << val(stride) << ") : \"cc\");\ngoto " << name(exit) << ";\n";
        return true;
    }

    // LLVM can give a two-trip loop both a first-iteration flag and a 0/1
    // index. Test the index directly so the flag needn't survive calls.
    string branchCondition(Value *condition) {
        auto *flag = dyn_cast<PHINode>(condition);
        if (flag && flag->hasOneUse() && flag->getNumIncomingValues() == 2) {
            for (auto &index : flag->getParent()->phis()) {
                if (!index.getType()->isIntegerTy(32) || index.use_empty())
                    continue;
                if (llvm::all_of(flag->blocks(), [&](BasicBlock *bb) {
                        auto *bit = dyn_cast<ConstantInt>(flag->getIncomingValueForBlock(bb));
                        auto *n = dyn_cast<ConstantInt>(index.getIncomingValueForBlock(bb));
                        return bit && n && n->equalsInt(bit->isZero());
                    }))
                    return "!" + name(&index);
            }
        }
        return val(condition);
    }

    // PHIs on one edge form a parallel copy, including cycles and swaps.
    void edge(BasicBlock &from, BasicBlock *to) {
        cout << "{\n";
        for (auto &p : to->phis())
            cout << type(p.getType()) << " t" << name(&p) << "="
                 << val(p.getIncomingValueForBlock(&from)) << ";\n";
        for (auto &p : to->phis())
            cout << name(&p) << "=t" << name(&p) << ";\n";
        cout << "goto " << name(to) << ";}\n";
    }

    void section(const GlobalObject &g) {
        if (!g.hasSection())
            return;
        if (g.getSection() == ".pmdata" && isa<GlobalVariable>(g))
            cout << "__pm ";
        else {
            if (g.getSection().find_first_of("\r\n") != StringRef::npos)
                unsupported(&g);
            cout << "__attribute__((section(" << std::quoted(g.getSection().str()) << "))) ";
        }
    }

    void signature(Function &f, string symbol) {
        if (f.isVarArg())
            unsupported(&f);
        if (f.hasFnAttribute("sharc.interrupt"))
            cout << "__attribute__((interrupt)) ";
        section(f);
        if (f.hasLocalLinkage())
            cout << "static ";
        cout << type(f.getReturnType()) << " " << symbol << "(";
        if (f.arg_empty())
            cout << "void";
        for (auto &a : f.args()) {
            if (a.hasByValAttr())
                unsupported(&a);
            cout << (a.getArgNo() ? "," : "") << type(a.getType()) << " " << name(&a);
        }
        cout << ")";
    }

    // Pipeline short independent streams. Read the next sample while computing
    // the second operation, then store the old R1 in parallel with the next
    // multiply. No loads outside the range and no reassociation of float ops.
    void pipeline(unsigned n, Value *src, Value *dst, Value *gain, Value *second, bool clip) {
        cout << "asm volatile(\"I4 = %0; " << (second ? "I5" : "I13") << " = %1; R0 = DM(I4, 1);";
        if (!second) {
            // Type 1 dual transfers read the old registers; DM and PM use
            // separate DAGs (PGR 9-4..9-7, 6-3). Immediate moves: PGR 9-17.
            const char *op = clip ? "F1 = CLIP F0 BY %F2" : "F1 = F0 * %F2";
            cout << op << ", R0 = DM(I4, 1);";
            for (unsigned k = 2; k < n; ++k)
                cout << op << ", R0 = DM(I4, M6), PM(I13, M14) = R1;";
            cout << op << ", PM(I13, 1) = R1; PM(I13, 1) = R1;";
        } else {
            cout << "F1 = F0 * %F2;";
            for (unsigned k = 1; k <= n; ++k) {
                cout << (clip ? "F1 = CLIP F1 BY %F3" : "F1 = F1 * %F3");
                cout << (k < n ? ", " : ";");
                if (k < n)
                    cout << "R0 = DM(I4, 1); F1 = F0 * %F2, ";
                cout << "DM(I5, 1) = R1;";
            }
        }
        cout << "\" : : \"r\"(" << val(src) << "),\"r\"(" << val(dst) << "),\"r\"(" << val(gain)
             << ")";
        if (second)
            cout << ",\"r\"(" << val(second) << ")";
        cout << " : \"R0\",\"R1\",\"I4\",\"" << (second ? "I5" : "I13") << "\",\"memory\");\n";
    }

    bool atWord(Value *p, Value *base, unsigned index) {
        APInt off(32, 0), start(32, 0);
        return p->stripAndAccumulateConstantOffsets(dl, off, true) ==
                   base->stripAndAccumulateConstantOffsets(dl, start, true) && off - start == index * 4;
    }

    // Clang hoists the common input of a matrix-vector product out of the row
    // loop. Reload a readonly, restricted input instead of spilling the row.
    Instruction *rowDot(LoadInst *first) {
        if (!first->getType()->isFloatTy() || !first->isSimple() || !first->hasOneUse())
            return nullptr;
        auto *weights = first->getPointerOperand();
        Argument *input = nullptr;
        Value *bias = nullptr;
        BinaryOperator *last = nullptr;
        unsigned n = 0;
        auto *w = first;
        while (n < 32) {
            auto *mul = dyn_cast<BinaryOperator>(w->getNextNode());
            if (!mul || mul->getOpcode() != Instruction::FMul || !mul->hasOneUse() || mul->getOperand(1) != w)
                break;
            auto *x = dyn_cast<LoadInst>(mul->getOperand(0));
            auto *add = dyn_cast<BinaryOperator>(mul->getNextNode());
            if (!x || !x->isSimple() || !add || add->getOpcode() != Instruction::FAdd || add->getOperand(1) != mul)
                break;
            if (!n) {
                input = dyn_cast<Argument>(x->getPointerOperand());
                if (!input || !input->hasNoAliasAttr() || !input->onlyReadsMemory() ||
                    !input->hasAttribute(Attribute::NoFree))
                    return nullptr;
                bias = add->getOperand(0);
            } else if (add->getOperand(0) != last || !atWord(x->getPointerOperand(), input, n))
                break;
            ++n;
            last = add;
            auto *g = dyn_cast<GetElementPtrInst>(add->getNextNode());
            if (!add->hasOneUse() || !g || !g->hasOneUse() || !atWord(g, weights, n))
                break;
            w = dyn_cast<LoadInst>(g->getNextNode());
            if (!w || w->getPointerOperand() != g || !w->isSimple() || !w->hasOneUse())
                break;
        }
        if (n < 4)
            return nullptr;
        dotProduct(n, input, weights, bias, last);
        return last;
    }

    void dotProduct(unsigned n, Value *input, Value *weights, Value *bias, Value *last) {
        // Same-block DM/PM reads serialize (PGR 7-20). Multiply two pairs in
        // SIMD but add in order on PEx (PGR 6-26, 9-22). Only use internal
        // normal words: external 2137x memory supplies one lane (PGR 4-103).
        bool square = input == weights;
        if (n >= (square ? 32u : 64u) && !(n & 1)) {
            cout << "if((unsigned)(" << val(input) << "-0x80000u)<=" << 0x80000 - n << "u";
            if (!square)
                cout << " && (unsigned)(" << val(weights) << "-0x80000u)<=" << 0x80000 - n
                     << "u && (" << val(input) << "^" << val(weights) << ")<0x20000u";
            cout << "){asm volatile(\"I4 = %1; M4 = 2; R8 = %2;";
            if (!square)
                cout << "I13 = %3; M12 = 2;";
            cout << "BIT SET MODE1 0x200000; NOP; R0 = DM(I4, M4);";
            if (square) {
                cout << "F12 = F0 * F0; LCNTR = " << n / 2 - 1 << ", DO (PC, 3) UNTIL LCE;"
                     << "F8 = F8 + F12, R12 = S12; F8 = F8 + F12, R0 = DM(I4, M4); F12 = F0 * F0;";
            } else {
                cout << "R4 = PM(I13, M12); F12 = F0 * F4, R0 = DM(I4, M4); LCNTR = " << n / 2 - 2
                     << ", DO (PC, 3) UNTIL LCE; F8 = F8 + F12, R12 = S12; R4 = PM(I13, M12);"
                     << "F12 = F0 * F4, F8 = F8 + F12, R0 = DM(I4, M4);"
                     << "F8 = F8 + F12, R12 = S12; R4 = PM(I13, M12); F12 = F0 * F4, F8 = F8 + F12;";
            }
            cout << "F8 = F8 + F12, R12 = S12; BIT CLR MODE1 0x200000; NOP; %F0 = F8 + F12;\""
                 << " : \"=r\"(" << name(last) << ") : \"r\"(" << val(input) << "),\"r\"(" << val(bias) << ")";
            if (!square)
                cout << ",\"r\"(" << val(weights) << ")";
            cout << " : \"R0\",\"R8\",\"R12\",\"I4\",\"M4\","
                 << (square ? "" : "\"R4\",\"I13\",\"M12\",") << "\"memory\");}else ";
        }
        // Separate multiply and add, in source order. The ALU reads the previous
        // product while the multiplier consumes the previous loads (PGR 9-4..9-7, 12-14).
        const char *read = "R0 = DM(I4, M6), R4 = PM(I13, M14);";
        cout << "asm volatile(\"I4 = %1; I13 = %2; R8 = %3;" << read << "F12 = F0 * F4, " << read;
        // A single-instruction counter loop (PGR 4-46, 10-18) consumes n-2 pairs.
        if (n > 24)
            cout << "LCNTR = " << n - 2 << ", DO (PC, 1) UNTIL LCE;";
        for (unsigned k = 0; k < (n > 24 ? 1 : n - 2); ++k)
            cout << "F12 = F0 * F4, F8 = F8 + F12, " << read;
        cout << "F12 = F0 * F4, F8 = F8 + F12; %F0 = F8 + F12;\" : \"=r\"(" << name(last)
             << ") : \"r\"(" << val(input) << "),\"r\"(" << val(weights) << "),\"r\"(" << val(bias)
             << ") : \"R0\",\"R4\",\"R8\",\"R12\",\"I4\",\"I13\",\"memory\");\n";
    }

    // Scalar replacement can separate a whole range of scaled reads from
    // their stores (e.g. two channels interleaved into a temporary array).
    // Sink a run to its last store only if every crossed memory access permits it.
    struct Chain {
        LoadInst *load;
        BinaryOperator *scale, *gain;
        StoreInst *store;
    };
    SmallVector<Chain> scaledRun(LoadInst *first) {
        SmallVector<Chain> run;
        auto *bb = first->getParent();
        auto *cursor = static_cast<Instruction *>(first);
        auto next = [&](Instruction *i) -> Instruction * {
            if (!i || !i->hasOneUse())
                return nullptr;
            auto *u = dyn_cast<Instruction>(*i->user_begin());
            return u && u->getParent() == bb && u->getOperand(0) == i ? u : nullptr;
        };
        while (run.size() < 24) {
            auto *load = dyn_cast<LoadInst>(cursor);
            if (!load || !load->isSimple() || !load->getType()->isFloatTy())
                break;
            auto *scale = dyn_cast_or_null<BinaryOperator>(next(load));
            auto *gain = dyn_cast_or_null<BinaryOperator>(next(scale));
            auto *store = dyn_cast_or_null<StoreInst>(next(gain));
            if (!store || !store->isSimple() || scale->getOpcode() != Instruction::FMul ||
                gain->getOpcode() != Instruction::FMul || load->getNextNode() != scale)
                break;
            if (!run.empty() &&
                (scale->getOperand(1) != run.front().scale->getOperand(1) ||
                 gain->getOperand(1) != run.front().gain->getOperand(1) ||
                 !atWord(load->getPointerOperand(), first->getPointerOperand(), run.size()) ||
                 !atWord(store->getPointerOperand(), run.front().store->getPointerOperand(), run.size()) ||
                 !run.back().store->comesBefore(store)))
                break;
            run.push_back({load, scale, gain, store});
            cursor = scale->getNextNode();
            if (isa<GetElementPtrInst>(cursor))
                cursor = cursor->getNextNode();
        }
        if (run.size() < 4)
            return {};
        auto &aa = analyses.getResult<AAManager>(*bb->getParent());
        auto size = LocationSize::precise(run.size() * 4);
        MemoryLocation src(first->getPointerOperand(), size),
            dst(run.front().store->getPointerOperand(), size);
        if (!aa.isNoAlias(src, dst))
            return {};
        for (Instruction *i = first; i != run.back().store; i = i->getNextNode()) {
            if (!i->mayReadOrWriteMemory())
                continue;
            if (auto *s = dyn_cast<StoreInst>(i)) {
                if (!s->isSimple())
                    return {};
                if (llvm::any_of(run, [&](const Chain &c) { return c.store == s; }))
                    continue;
                if (!aa.isNoAlias(src, MemoryLocation::get(s)) ||
                    !aa.isNoAlias(dst, MemoryLocation::get(s)))
                    return {};
            } else if (auto *l = dyn_cast<LoadInst>(i)) {
                if (!l->isSimple() || !aa.isNoAlias(dst, MemoryLocation::get(l)))
                    return {};
            } else
                return {};
        }
        return run;
    }

    // Unrolled one-pole filter: y += gain * (x - y). Keep both stores and
    // reload the coefficient on each step: any of the four buffers can alias.
    bool onePole(LoadInst *first, SmallPtrSetImpl<Instruction *> &skip) {
        if (!first->getType()->isFloatTy() || !first->hasOneUse())
            return false;
        SmallVector<Instruction *> steps;
        Value *src = nullptr, *dst = nullptr, *state = nullptr, *initial = nullptr;
        auto *cursor = static_cast<Instruction *>(first);
        Instruction *last = nullptr;
        unsigned n = 0;
        while (n < 24 && isa<LoadInst>(cursor)) {
            Instruction *step[7] = {};
            for (auto &i : step) {
                if (cursor->isTerminator() || skip.contains(cursor))
                    break;
                i = cursor;
                cursor = cursor->getNextNode();
                while (!steps.empty() && isa<GetElementPtrInst>(cursor))
                    cursor = cursor->getNextNode();
            }
            auto [coeff, input, sub, mul, add, output, save] = step;
            if (!save)
                break;
            auto *x = dyn_cast<LoadInst>(input);
            auto *y = dyn_cast<StoreInst>(output);
            auto *z = dyn_cast<StoreInst>(save);
            if (!x || !y || !z || !x->isSimple() || !y->isSimple() || !z->isSimple() ||
                !cast<LoadInst>(coeff)->isSimple() || cast<LoadInst>(coeff)->getPointerOperand() != first->getPointerOperand() ||
                !coeff->hasOneUse() || !x->hasOneUse() || !sub->hasOneUse() || !mul->hasOneUse() ||
                sub->getOpcode() != Instruction::FSub || sub->getOperand(0) != input ||
                mul->getOpcode() != Instruction::FMul || mul->getOperand(0) != coeff || mul->getOperand(1) != sub ||
                add->getOpcode() != Instruction::FAdd || add->getOperand(0) != sub->getOperand(1) ||
                add->getOperand(1) != mul || y->getValueOperand() != add || z->getValueOperand() != add)
                break;
            if (steps.empty()) {
                src = x->getPointerOperand();
                dst = y->getPointerOperand();
                state = z->getPointerOperand();
                initial = sub->getOperand(1);
            } else if (sub->getOperand(1) != last || !last->hasNUses(4) || z->getPointerOperand() != state ||
                       !atWord(x->getPointerOperand(), src, n) || !atWord(y->getPointerOperand(), dst, n))
                break;
            last = add;
            ++n;
            steps.append(std::begin(step), std::end(step));
        }
        if (n < 4)
            return false;
        // Dual DM/PM reads and scalar stores, counter loop (PGR 9-4..7, 4-46).
        cout << "asm volatile(\"I4 = %1; I5 = %2; I13 = %3; I12 = %4; R8 = %5; LCNTR = "
             << n << ", DO (PC, 6) UNTIL LCE; R0 = DM(I4, M6), R4 = PM(I13, M13);"
             << "F0 = F0 - F8; F0 = F4 * F0; F8 = F8 + F0; DM(I5, 1) = R8; PM(0, I12) = R8; %0 = R8;\""
             << " : \"=r\"(" << name(last) << ") : \"r\"(" << val(src) << "),\"r\"(" << val(dst)
             << "),\"r\"(" << val(first->getPointerOperand()) << "),\"r\"(" << val(state) << "),\"r\"(" << val(initial)
             << ") : \"R0\",\"R4\",\"R8\",\"I4\",\"I5\",\"I12\",\"I13\",\"memory\");\n";
        skip.insert(steps.begin(), steps.end());
        return true;
    }

    // Recover alternating planar or packed channels without moving a read
    // ahead of the preceding store. A packed pair shares one advancing DAG.
    bool stereoTransfer(LoadInst *first, SmallPtrSetImpl<Instruction *> &skip) {
        if (!first->getType()->isFloatTy())
            return false;
        Instruction *cursor = first;
        auto advance = [&]() {
            do {
                cursor = cursor->getNextNode();
            } while (isa<GetElementPtrInst>(cursor));
        };
        Value *src[2], *dst[2], *gain = nullptr;
        bool packedIn = false, packedOut = false;
        SmallVector<Instruction *> matched;
        unsigned n = 0;
        while (n < 48 && isa<LoadInst>(cursor) && !skip.contains(cursor)) {
            auto *load = cast<LoadInst>(cursor);
            if (!load->isSimple() || !load->hasOneUse() || !load->getType()->isFloatTy())
                break;
            advance();
            auto *mul = dyn_cast<BinaryOperator>(cursor);
            if (mul) {
                if (mul->getOpcode() != Instruction::FMul || mul->getOperand(0) != load ||
                    !mul->hasOneUse() || (n && mul->getOperand(1) != gain))
                    break;
                gain = mul->getOperand(1);
                advance();
            } else if (gain)
                break;
            auto *store = dyn_cast<StoreInst>(cursor);
            if (!store || !store->isSimple() || store->getValueOperand() != (mul ? static_cast<Value *>(mul) : load))
                break;
            auto address = [&](Value **base, bool &packed, Value *p) {
                if (n < 2) {
                    base[n] = p;
                    packed = n && atWord(p, base[0], 1);
                    return true;
                }
                return packed ? atWord(p, base[0], n) : atWord(p, base[n % 2], n / 2);
            };
            if (!address(src, packedIn, load->getPointerOperand()) ||
                !address(dst, packedOut, store->getPointerOperand()) || (packedIn && packedOut))
                break;
            matched.push_back(load);
            if (mul)
                matched.push_back(mul);
            matched.push_back(store);
            ++n;
            advance();
        }
        if (n < 8)
            return false;
        unsigned width = gain ? 3 : 2;
        for (auto *p = first->getNextNode(); p != matched[2 * width - 1]; p = p->getNextNode())
            if (isa<GetElementPtrInst>(p)) {
                cout << name(p) << "=" << expr(*p) << ";\n";
                skip.insert(p);
            }
        skip.insert(matched.begin(), matched.begin() + (n & ~1u) * width);
        SmallVector<Value *> args{src[0], dst[0]};
        cout << "asm volatile(\"I4 = %0; I5 = %1;";
        if (!packedIn) {
            cout << "I12 = %2;";
            args.push_back(src[1]);
        }
        if (!packedOut) {
            cout << "I13 = %" << args.size() << ";";
            args.push_back(dst[1]);
        }
        cout << "LCNTR = " << n / 2 << ", DO (PC, " << (gain ? 6 : 4) << ") UNTIL LCE;";
        for (int lane = 0; lane < 2; ++lane) {
            cout << (lane && !packedIn ? "R0 = PM(I12, 1);" : "R0 = DM(I4, 1);");
            if (gain)
                cout << "F0 = F0 * %F" << args.size() << ";";
            cout << (lane && !packedOut ? "PM(I13, 1) = R0;" : "DM(I5, 1) = R0;");
        }
        if (gain)
            args.push_back(gain);
        cout << "\" : : ";
        for (unsigned i = 0; i < args.size(); ++i)
            cout << (i ? "," : "") << "\"r\"(" << val(args[i]) << ")";
        cout << " : \"R0\",\"I4\",\"I5\",\"I12\",\"I13\",\"memory\");\n";
        return true;
    }

    // A short unrolled ring transfer normally stays within one span. Keep the
    // original scalar order even when the two buffers overlap or the index wraps.
    Instruction *ringTransfer(Instruction *first) {
        bool write = isa<LoadInst>(first);
        Instruction *cursor = first;
        Value *ring = nullptr, *linear = nullptr, *start = nullptr;
        ConstantInt *limit = nullptr;
        SelectInst *last = nullptr;
        SmallVector<GetElementPtrInst *> addresses;
        unsigned n = 0;
        while (n < 32) {
            auto *load = write ? dyn_cast<LoadInst>(cursor) : nullptr;
            if (write && !load)
                break;
            auto *inc = dyn_cast<BinaryOperator>(write ? load->getNextNode() : cursor);
            if (!inc || inc->getOpcode() != Instruction::Add || !inc->getType()->isIntegerTy(32) ||
                !inc->hasNUses(2) || inc->getOperand(1) != ConstantInt::get(inc->getType(), 1))
                break;
            auto *index = inc->getOperand(0);
            auto *gep = dyn_cast<GetElementPtrInst>(inc->getNextNode());
            if (!gep || !gep->hasOneUse() || gep->getNumIndices() != 1 || gep->getOperand(1) != index ||
                dl.getTypeAllocSize(gep->getSourceElementType()) != 4)
                break;
            if (!write)
                load = dyn_cast<LoadInst>(gep->getNextNode());
            if (!load || !load->isSimple() || !load->hasOneUse() || !load->getType()->isFloatTy())
                break;
            auto *store = dyn_cast<StoreInst>((write ? cast<Instruction>(gep) : load)->getNextNode());
            if (!store || !store->isSimple() || store->getValueOperand() != load ||
                (write ? store->getPointerOperand() : load->getPointerOperand()) != gep)
                break;
            auto *cmp = dyn_cast<ICmpInst>(store->getNextNode());
            if (!cmp || !cmp->hasOneUse() || cmp->getPredicate() != ICmpInst::ICMP_EQ || cmp->getOperand(0) != inc)
                break;
            auto *bound = dyn_cast<ConstantInt>(cmp->getOperand(1));
            auto *select = dyn_cast<SelectInst>(cmp->getNextNode());
            if (!bound || !select || select->getCondition() != cmp || select->getFalseValue() != inc ||
                select->getTrueValue() != ConstantInt::get(inc->getType(), 0))
                break;
            auto *p = write ? load->getPointerOperand() : store->getPointerOperand();
            if (!n) {
                start = index;
                ring = gep->getPointerOperand();
                linear = p;
                limit = bound;
            } else if (index != last || !last->hasNUses(2) || ring != gep->getPointerOperand() ||
                       limit != bound || !atWord(p, linear, n))
                break;
            last = select;
            ++n;
            cursor = select->getNextNode();
            if (auto *addr = dyn_cast<GetElementPtrInst>(cursor); write && addr && addr->hasAllConstantIndices()) {
                addresses.push_back(addr);
                cursor = addr->getNextNode();
            }
        }
        if (n < 4 || limit->getZExtValue() <= n)
            return nullptr;
        // Constant-offset addresses can also feed later instructions outside the run.
        for (auto *addr : addresses)
            if (addr->comesBefore(last))
                cout << name(addr) << "=" << expr(*addr) << ";\n";
        string a = "((float*)" + val(ring) + ")[pos]", b = "((float*)" + val(linear) + ")[k]";
        string copy = write ? a + "=" + b : b + "=" + a;
        cout << "{unsigned pos=" << val(start) << ";if(pos<" << limit->getZExtValue() - n
             << "u){asm volatile(\"I4 = %0; I5 = %1;";
        for (unsigned k = 0; k < n; ++k)
            cout << "R0 = DM(I4, 1); DM(I5, 1) = R0;";
        string span = val(ring) + "+pos";
        cout << "\" : : \"r\"(" << (write ? val(linear) : span) << "),\"r\"(" << (write ? span : val(linear))
             << ") : \"R0\",\"I4\",\"I5\",\"memory\");pos+=" << n << ";}else{"
             << "for(unsigned k=0;k<" << n << ";++k){" << copy << ";if(++pos==" << val(limit)
             << ")pos=0;}}" << name(last) << "=pos;}\n";
        return last;
    }

    // Pair the reads but finish each store before the next pair: either input
    // may overlap the output. Leave shared address calculations in the IR.
    bool vectorStream(LoadInst *first, SmallPtrSetImpl<Instruction *> &skip) {
        if (!first->getType()->isFloatTy())
            return false;
        auto *cursor = static_cast<Instruction *>(first);
        Value *left = nullptr, *right = nullptr, *out = nullptr;
        StoreInst *firstStore = nullptr;
        unsigned op = 0, n = 0;
        SmallVector<Instruction *> matched;
        auto next = [&]() {
            auto *i = cursor;
            do {
                cursor = cursor->getNextNode();
            } while (isa_and_nonnull<GetElementPtrInst>(cursor));
            return i;
        };
        auto contiguous = [&](Value *&base, Value *p) {
            if (!n) {
                base = p;
                return true;
            }
            return atWord(p, base, n);
        };
        while (n < 24 && isa<LoadInst>(cursor) && !skip.contains(cursor)) {
            auto *x = cast<LoadInst>(next());
            if (!x->isSimple() || !x->hasOneUse() || !contiguous(left, x->getPointerOperand()))
                break;
            auto *y = dyn_cast<LoadInst>(cursor);
            if (n && bool(y) != bool(right))
                break;
            if (y) {
                if (!y->isSimple() || !y->hasOneUse() || !contiguous(right, y->getPointerOperand()))
                    break;
                next();
            }
            auto *calc = next();
            auto code = calc->getOpcode();
            if (y ? (code != Instruction::FAdd && code != Instruction::FSub) : code != Instruction::FNeg)
                break;
            if ((n && op != code) || !calc->getType()->isFloatTy() || !calc->hasOneUse() ||
                calc->getOperand(0) != x || (y && calc->getOperand(1) != y))
                break;
            auto *store = dyn_cast<StoreInst>(next());
            if (!store || !store->isSimple() || store->getValueOperand() != calc ||
                !contiguous(out, store->getPointerOperand()))
                break;
            op = code;
            if (!n)
                firstStore = store;
            if (y)
                matched.push_back(y);
            matched.append({x, calc, store});
            ++n;
        }
        if (n < 4)
            return false;
        // The first store and second input may form their addresses after the first load.
        for (auto *p = first->getNextNode(); p != firstStore; p = p->getNextNode()) {
            if (isa<GetElementPtrInst>(p)) {
                cout << name(p) << "=" << expr(*p) << ";\n";
                skip.insert(p);
            }
        }
        skip.insert(matched.begin(), matched.end());
        if (!right) {
            // Read one word ahead unless that word is the current destination.
            cout << "if(" << val(out) << "!=" << val(left) << "+1u){\n"
                 << "asm volatile(\"I4 = %0; I5 = %1; R0 = DM(I4, 1);";
            for (unsigned k = 1; k < n; ++k)
                cout << "F1 = -F0, R0 = DM(I4, 1); DM(I5, 1) = R1;";
            cout << "F1 = -F0; DM(I5, 1) = R1;";
            cout << "\" : : \"r\"(" << val(left) << "),\"r\"(" << val(out)
                 << ") : \"R0\",\"R1\",\"I4\",\"I5\",\"memory\");\n"
                 << "}else for(unsigned k=0;k<" << n << ";++k)((float*)" << val(out)
                 << ")[k]=-((float*)" << val(left) << ")[k];\n";
            return true;
        }
        // Type 1 parallel DM and PM reads (PGR 9-4..9-7, 6-3).
        cout << "asm volatile(\"I4 = %0; I13 = %1; I5 = %2;";
        for (unsigned k = 0; k < n; ++k)
            cout << "R0 = DM(I4, M6), R1 = PM(I13, M14); F0 = F0 "
                 << (op == Instruction::FAdd ? '+' : '-') << " F1; DM(I5, 1) = R0;";
        cout << "\" : : \"r\"(" << val(left) << "),\"r\"(" << val(right) << "),\"r\"(" << val(out)
             << ") : \"R0\",\"R1\",\"I4\",\"I5\",\"I13\",\"memory\");\n";
        return true;
    }

    // Clang unrolls short contiguous gain and clip loops. Recover the stream before
    // sharc-cc schedules it, otherwise every element needs two new addresses.
    // Preserve the original load/store order even for overlapping ranges.
    Instruction *stream(LoadInst *first) {
        if (!first->getType()->isFloatTy())
            return nullptr;
        Value *src = first->getPointerOperand(), *dst = nullptr, *gain = nullptr, *limit = nullptr;
        Value *second = nullptr;
        Instruction *end = nullptr;
        unsigned n = 0;
        auto *cursor = static_cast<Instruction *>(first);
        while (cursor) {
            auto address = [&](Value *base) -> Value * {
                if (!n)
                    return base;
                auto *g = dyn_cast<GetElementPtrInst>(cursor);
                if (!g || !g->hasNUses(src == dst ? 2 : 1))
                    return nullptr;
                if (!atWord(g, base, n))
                    return nullptr;
                cursor = g->getNextNode();
                return g;
            };
            auto *input = address(src);
            auto *load = dyn_cast<LoadInst>(cursor);
            if (!input || !load || !load->isSimple() || !load->hasOneUse() ||
                load->getPointerOperand() != input)
                break;
            Instruction *sample = load;
            if (auto *mul = dyn_cast<BinaryOperator>(load->getNextNode())) {
                if (mul->getOpcode() != Instruction::FMul || mul->getOperand(0) != load ||
                    !(mul->hasNUses(second ? 2 : 1) || (!n && mul->hasNUses(2))))
                    break;
                if (!n)
                    gain = mul->getOperand(1);
                if (gain != mul->getOperand(1))
                    break;
                sample = mul;
            } else if (gain)
                break;
            cursor = sample->getNextNode();
            auto *clip = dyn_cast<CallInst>(cursor);
            if (clip) {
                auto *f = clip->getCalledFunction();
                if (!sample->hasOneUse() || !f || !f->isDeclaration() || f->getName() != "fclipf" || !clip->hasOneUse() ||
                    clip->arg_size() != 2 || clip->getArgOperand(0) != sample)
                    break;
                if (!n)
                    limit = clip->getArgOperand(1);
                if (limit != clip->getArgOperand(1))
                    break;
                cursor = clip->getNextNode();
            } else if (limit || !gain)
                break;
            auto *output = src == dst ? input : address(dst);
            auto *store = dyn_cast<StoreInst>(cursor);
            if (!store || !store->isSimple() ||
                store->getValueOperand() != (clip ? clip : sample))
                break;
            if (!n)
                dst = store->getPointerOperand();
            else if (store->getPointerOperand() != output)
                break;
            end = store;
            cursor = store->getNextNode();
            if (!sample->hasOneUse()) {
                auto *other = address(second);
                auto *copy = dyn_cast<StoreInst>(cursor);
                if (!copy || !copy->isSimple() || copy->getValueOperand() != sample ||
                    (n && copy->getPointerOperand() != other))
                    return nullptr;
                second = n ? second : copy->getPointerOperand();
                end = copy;
                cursor = copy->getNextNode();
            }
            ++n;
        }
        if (n < 4)
            return nullptr;
        if (second) {
            // Chained assignments save a dry signal before writing the wet
            // buffer. Either output may overlap a later input: keep store order.
            cout << "for(unsigned k=0;k<" << n << ";++k){float sample=((float*)" << val(src)
                 << ")[k]*" << val(gain) << ";((float*)" << val(dst) << ")[k]=sample;((float*)"
                 << val(second) << ")[k]=sample;}\n";
            return end;
        }
        if (!gain) {
            if (src != dst || n > 24 || first->getFunction()->hasOptSize())
                return nullptr;
            pipeline(n, src, dst, limit, nullptr, true);
            return end;
        }
        auto &aa = analyses.getResult<AAManager>(*first->getFunction());
        auto bytes = LocationSize::precise(4 * n);
        if (n <= 24 && !first->getFunction()->hasOptSize()) {
            bool independent = src == dst || aa.isNoAlias(src, bytes, dst, bytes);
            // A loaded pointer cannot name a local array whose address has not
            // escaped yet, even when a later call will capture the array.
            auto *local = dyn_cast<AllocaInst>(getUnderlyingObject(dst));
            auto *source = dyn_cast<LoadInst>(getUnderlyingObject(src));
            if (!independent && local && source && source->getParent() == first->getParent()) {
                auto &dom = analyses.getResult<DominatorTreeAnalysis>(*first->getFunction());
                independent = !PointerMayBeCapturedBefore(local, true, source, &dom);
            }
            // The dual-transfer path advances two reads, the clipped path one.
            if (!independent) {
                if (limit)
                    cout << "if(" << val(src) << "+1u!=" << val(dst) << "){\n";
                else
                    cout << "if((unsigned)(" << val(dst) << "-" << val(src) << "-1u)>=2u){\n";
            }
            pipeline(n, src, dst, gain, limit, limit != nullptr);
            if (independent)
                return end;
            cout << "}else ";
        }
        cout << "for(unsigned k=0;k<" << n << ";++k){float sample=((float*)" << val(src) << ")[k]*"
             << val(gain) << ";\n";
        if (limit)
            cout << "sample=__builtin_fclipf(sample," << val(limit) << ");\n";
        cout << "((float*)" << val(dst) << ")[k]=sample;}\n";
        return end;
    }

    // A perfect nest can reuse its DAG pointers across rows. The last move
    // advances to the next row's first word instead of the next column.
    unsigned transferRows(Loop *inner, ScalarEvolution &se, LoadInst *load, StoreInst *store) {
        auto *outer = inner->getParentLoop();
        if (!outer || outer->getParentLoop() || outer->getNumBlocks() != 3 || !outer->getExitBlock() ||
            outer->getHeader()->getSingleSuccessor() != inner->getHeader() ||
            inner->getExitBlock() != outer->getLoopLatch() || outer->getExitingBlock() != outer->getLoopLatch() ||
            (!load && !outer->isLoopInvariant(store->getValueOperand())))
            return 0;
        unsigned rows = se.getSmallConstantTripCount(outer);
        if (rows < 4 || rows > 256)
            return 0;
        for (auto *block : {outer->getHeader(), outer->getLoopLatch()})
            for (auto &i : *block)
                if (!isa<PHINode, GetElementPtrInst, BinaryOperator, ICmpInst, CondBrInst, UncondBrInst>(i) ||
                    llvm::any_of(i.users(), [&](User *u) { return !outer->contains(cast<Instruction>(u)); }))
                    return 0;
        auto advancesOneWord = [&](Value *ptr) {
            const SCEV *start = cast<SCEVAddRecExpr>(se.getSCEV(ptr))->getStart();
            // An address can also include a lane-bank index whose range
            // proves it constant for every iteration of this nest.
            if (auto *sum = dyn_cast<SCEVAddExpr>(start)) {
                start = nullptr;
                for (const SCEV *term : sum->operands()) {
                    if (se.isLoopInvariant(term, outer) || se.getUnsignedRange(term).isSingleElement())
                        continue;
                    if (start)
                        return false;
                    start = term;
                }
            }
            auto *rec = dyn_cast_or_null<SCEVAddRecExpr>(start);
            return rec && rec->getLoop() == outer && rec->isAffine() &&
                   rec->getStepRecurrence(se) == se.getConstant(Type::getInt32Ty(ptr->getContext()), 4);
        };
        if (!advancesOneWord(store->getPointerOperand()) || (load && !advancesOneWord(load->getPointerOperand())))
            return 0;
        return rows;
    }

    // Zero denotes a stride that cannot use immediate post-modify addressing.
    int wordStride(Value *ptr, Loop *loop, ScalarEvolution &se) {
        auto *rec = dyn_cast<SCEVAddRecExpr>(se.getSCEV(ptr));
        if (!rec || rec->getLoop() != loop || !rec->isAffine())
            return 0;
        auto *step = dyn_cast<SCEVConstant>(rec->getStepRecurrence(se));
        if (!step || !step->getAPInt().isSignedIntN(8))
            return 0;
        int bytes = step->getAPInt().getSExtValue();
        return bytes % 4 ? 0 : bytes / 4;
    }

    // dst[k] = dst[k]*a + b*src[k]. Pipeline the store one pair behind
    // the reads; a forward overlap must still see every preceding store.
    void pairedUpdate(ArrayRef<Instruction *> body, unsigned count, Loop *loop) {
        if (body.size() != 6 || count < 64 || count > 65535 || (count & 1))
            return;
        auto *dst = dyn_cast<LoadInst>(body[0]);
        auto *src = dyn_cast<LoadInst>(body[2]);
        auto *store = dyn_cast<StoreInst>(body[5]);
        if (!dst || !src || !store || store->getPointerOperand() != dst->getPointerOperand() ||
            store->getValueOperand() != body[4] || body[4]->getOpcode() != Instruction::FAdd ||
            body[4]->getOperand(0) != body[1] || body[4]->getOperand(1) != body[3] ||
            llvm::any_of(body.drop_back(), [](Instruction *i) { return !i->hasOneUse(); }))
            return;
        auto gain = [&](Instruction *mul, LoadInst *load) -> Value * {
            if (mul->getOpcode() != Instruction::FMul)
                return nullptr;
            for (int i : {0, 1})
                if (mul->getOperand(i) == load && loop->isLoopInvariant(mul->getOperand(1 - i)))
                    return mul->getOperand(1 - i);
            return nullptr;
        };
        auto *a = gain(body[1], dst), *b = gain(body[3], src);
        if (!a || !b)
            return;
        auto d = val(dst->getPointerOperand()), s = val(src->getPointerOperand());
        // PGR 4-103, 6-26..28: only pair internal normal words and copy
        // both gain registers to PEy before enabling SIMD.
        cout << "if((unsigned)(" << d << "-0x80000u)<=" << 0x80000 - count << "u && (unsigned)("
             << s << "-0x80000u)<=" << 0x80000 - count << "u && (unsigned)(" << d << "-" << s << ")>="
             << count << "u){asm volatile(\"I4 = %0; I5 = %0; I13 = %1; M4 = 2; M12 = 2;"
             << "R4 = %2; R5 = %3; S4 = R4; S5 = R5; BIT SET MODE1 0x200000; NOP;"
             << "R0 = DM(I4, M4); F12 = F0 * F4, R1 = PM(I13, M12); F13 = F1 * F5, R0 = DM(I4, M4);"
             << "F8 = F12 + F13; LCNTR = " << count / 2 - 2 << ", DO (PC, 3) UNTIL LCE;"
             << "F12 = F0 * F4, R1 = PM(I13, M12); F13 = F1 * F5, R0 = DM(I4, M4);"
             << "F8 = F12 + F13, DM(I5, M4) = R8; F12 = F0 * F4, R1 = PM(I13, M12);"
             << "F13 = F1 * F5, DM(I5, M4) = R8; F8 = F12 + F13; DM(I5, M4) = R8;"
             << "BIT CLR MODE1 0x200000; NOP;\" : : \"r\"(" << d << "),\"r\"(" << s << "),\"r\"(" << val(a)
             << "),\"r\"(" << val(b) << ") : \"R0\",\"R1\",\"R4\",\"R5\",\"R8\",\"R12\",\"R13\","
             << "\"I4\",\"I5\",\"I13\",\"M4\",\"M12\",\"memory\");}else ";
    }

    // Gather one delayed sample per descriptor, copying and summing in order.
    // A conditional DM read keeps the length field untouched on the fast arm.
    bool ringGather(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        auto *wrap = branch->getSuccessor(0), *join = branch->getSuccessor(1);
        if (loop->getHeader() != &bb || loop->getNumBlocks() != 3 || loop->getLoopLatch() != join ||
            wrap->getSinglePredecessor() != &bb || wrap->getSingleSuccessor() != join ||
            !loop->contains(wrap) || !loop->contains(join))
            return false;
        auto *idx = loop->getCanonicalInductionVariable();
        auto *sum = dyn_cast<PHINode>(&bb.front());
        if (!idx || !idx->getType()->isIntegerTy(32))
            return false;
        if (sum == idx)
            sum = dyn_cast<PHINode>(idx->getNextNode());
        if (!sum || !sum->getType()->isFloatTy())
            return false;
        auto *add = sum->getIncomingValueForBlock(join);
        SmallVector<LoadInst *> loads;
        StoreInst *store = nullptr;
        for (auto *block : {&bb, wrap, join}) {
            for (auto &i : *block) {
                if (&i != add && llvm::any_of(i.users(), [&](User *u) {
                        return !loop->contains(cast<Instruction>(u));
                    }))
                    return false;
                if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && !store)
                    loads.push_back(l);
                else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple() && !store)
                    store = s;
                else if (i.mayHaveSideEffects() || i.mayReadFromMemory())
                    return false;
            }
        }
        if (loads.size() != 5 || !store || loads[0]->getParent() != &bb || loads[1]->getParent() != &bb ||
            loads[2]->getParent() != wrap || loads[3]->getParent() != join || loads[4]->getParent() != join)
            return false;
        auto *row = dyn_cast<GetElementPtrInst>(loads[3]->getPointerOperand());
        auto *src = dyn_cast<GetElementPtrInst>(loads[4]->getPointerOperand());
        auto *dst = dyn_cast<GetElementPtrInst>(store->getPointerOperand());
        if (!row || !src || !dst || row->getNumIndices() != 1 || dst->getNumIndices() != 1 ||
            row->getOperand(1) != idx || dst->getOperand(1) != idx ||
            !loop->isLoopInvariant(row->getPointerOperand()) || !loop->isLoopInvariant(dst->getPointerOperand()) ||
            dl.getTypeAllocSize(dst->getSourceElementType()) != 4 || dl.getTypeAllocSize(src->getSourceElementType()) != 4 ||
            src->getNumIndices() != 1 || src->getPointerOperand() != loads[3] || store->getValueOperand() != loads[4] ||
            !loads[0]->getType()->isIntegerTy(32) || !atWord(loads[0]->getPointerOperand(), row, 2) ||
            !atWord(loads[1]->getPointerOperand(), row, 3) || !atWord(loads[2]->getPointerOperand(), row, 1) ||
            !match(add, m_FAdd(m_Specific(sum), m_Specific(loads[4]))))
            return false;
        auto *tail = dyn_cast<PHINode>(src->getOperand(1));
        if (!tail || tail->getParent() != join)
            return false;
        auto *diff = tail->getIncomingValueForBlock(&bb);
        CmpPredicate pred;
        if (!match(diff, m_NSWSub(m_Specific(loads[0]), m_Specific(loads[1]))) ||
            !match(branch->getCondition(), m_ICmp(pred, m_Specific(diff), m_Zero())) || pred != ICmpInst::ICMP_SLT ||
            !match(tail->getIncomingValueForBlock(wrap), m_c_Add(m_Specific(loads[2]), m_Specific(diff))))
            return false;
        auto &se = analyses.getResult<ScalarEvolutionAnalysis>(*bb.getParent());
        unsigned n = se.getSmallConstantTripCount(loop);
        int stride = wordStride(row, loop, se);
        if (n < 4 || n > 65535 || stride < 4 || stride > 31)
            return false;
        // Fetch the unconditional base alongside the subtraction. After the
        // postmodify, the optional length is at word one of the previous row.
        cout << "asm volatile(\"I4 = %1; I5 = %2; R0 = %3; M4 = " << 1 - stride << "; LCNTR = " << n
             << ", DO (PC,9) UNTIL LCE; R1 = DM(2,I4); R2 = DM(3,I4); R1 = R1 - R2, R3 = DM(I4," << stride
             << "); IF LT R2 = DM(M4,I4); IF LT R1 = R1 + R2; R1 = R1 + R3; I0 = R1; R1 = DM(0,I0); "
             << "F0 = F0 + F1, DM(I5,1) = R1; %0 = R0;\" : \"=r\"(" << name(add) << ") : \"r\"("
             << val(row->getPointerOperand()) << "),\"r\"(" << val(dst->getPointerOperand()) << "),\"r\"(" << val(sum)
             << ") : \"I0\",\"I4\",\"I5\",\"R0\",\"R1\",\"R2\",\"R3\",\"M4\",\"memory\");\n";
        edge(*join, loop->getExitBlock());
        return true;
    }

    // Update a one-pole state and scatter a weighted sample to each ring.
    // The write may change the next input or coefficient, so keep every
    // memory operation in order, including the length read after the write.
    bool ringScatter(ArrayRef<Instruction *> ops, Loop *loop, unsigned count) {
        using namespace PatternMatch;
        for (unsigned k = 0; k < ops.size(); ++k)
            if (isa<StoreInst>(ops[k]) != (k == 3 || k == 8 || k == 10))
                return false;
        auto *state = cast<LoadInst>(ops[0]), *rate = cast<LoadInst>(ops[1]), *src = cast<LoadInst>(ops[2]);
        auto *update = cast<StoreInst>(ops[3]);
        auto *head = cast<LoadInst>(ops[4]), *in = cast<LoadInst>(ops[5]), *gain = cast<LoadInst>(ops[6]);
        auto *base = cast<LoadInst>(ops[7]);
        auto *write = cast<StoreInst>(ops[8]), *advance = cast<StoreInst>(ops[10]);
        auto *size = cast<LoadInst>(ops[9]);
        auto *idx = loop->getCanonicalInductionVariable();
        auto stream = [&](LoadInst *l, unsigned bytes) -> GetElementPtrInst * {
            auto *g = dyn_cast<GetElementPtrInst>(l->getPointerOperand());
            return g && g->getNumIndices() == 1 && g->getOperand(1) == idx &&
                   loop->isLoopInvariant(g->getPointerOperand()) && dl.getTypeAllocSize(g->getSourceElementType()) == bytes
                       ? g : nullptr;
        };
        auto *row = stream(base, 20), *x = stream(src, 4), *y = stream(in, 4);
        auto *dst = dyn_cast<GetElementPtrInst>(write->getPointerOperand());
        if (!row || !x || !y || !dst || dst->getNumIndices() != 1 || dst->getOperand(1) != head ||
            dst->getPointerOperand() != base || dl.getTypeAllocSize(dst->getSourceElementType()) != 4 ||
            !state->getType()->isFloatTy() || !head->getType()->isIntegerTy(32) ||
            !atWord(state->getPointerOperand(), row, 4) || !atWord(head->getPointerOperand(), row, 2) ||
            !atWord(size->getPointerOperand(), row, 1) || !loop->isLoopInvariant(rate->getPointerOperand()) ||
            !atWord(gain->getPointerOperand(), rate->getPointerOperand(), 1) ||
            update->getPointerOperand() != state->getPointerOperand() || advance->getPointerOperand() != head->getPointerOperand())
            return false;
        Value *bias, *next;
        CmpPredicate end;
        auto *filtered = update->getValueOperand();
        if (!match(filtered, m_FAdd(m_Specific(state), m_FMul(m_Specific(rate),
                m_FSub(m_FSub(m_Specific(src), m_Value(bias)), m_Specific(state))))) || !loop->isLoopInvariant(bias) ||
            !match(write->getValueOperand(), m_FAdd(m_Specific(in), m_FMul(m_Specific(filtered), m_Specific(gain)))) ||
            !match(advance->getValueOperand(), m_Select(m_ICmp(end, m_Value(next), m_Specific(size)),
                                                        m_Zero(), m_Deferred(next))) || end != ICmpInst::ICMP_EQ ||
            !match(next, m_Add(m_Specific(head), m_One())))
            return false;
        // Pair loads with the preceding arithmetic, without crossing either
        // store. The multiply and add hide the old head's transfer to M4.
        cout << "asm volatile(\"I12 = %0; I5 = %1; I2 = %2; I3 = %3; R5 = %4; LCNTR = " << count
             << ", DO (PC,17) UNTIL LCE; R2 = DM(I5,1); F2 = F2 - F5, R0 = PM(2,I12); F2 = F2 - F0, R1 = DM(0,I2); "
             << "F2 = F1 * F2; F0 = F0 + F2; PM(2,I12) = R0; R3 = PM(0,I12); I0 = PM(-2,I12); R1 = DM(1,I2); "
             << "R3 = R3 + 1, M4 = R3; F0 = F0 * F1, R2 = DM(I3,1); F2 = F2 + F0; "
             << "DM(M4,I0) = R2; R4 = PM(-1,I12); COMP(R3,R4); IF EQ R3 = R3 XOR R3; PM(I12,5) = R3;\" : : \"r\"("
             << val(row->getPointerOperand()) << "+2u),\"r\"(" << val(x->getPointerOperand()) << "),\"r\"("
             << val(rate->getPointerOperand()) << "),\"r\"(" << val(y->getPointerOperand()) << "),\"r\"(" << val(bias)
             << ") : \"M4\",\"I0\",\"I2\",\"I3\",\"I12\",\"I5\",\"R0\",\"R1\",\"R2\",\"R3\",\"R4\",\"R5\",\"memory\");\n";
        edge(*loop->getHeader(), loop->getExitBlock());
        return true;
    }

    // Exchange one sample with each ring in an array of descriptors. Preserve
    // memory order: several descriptors may point at the very same storage.
    bool ringExchange(BasicBlock &bb, Loop *loop, ScalarEvolution &se) {
        using namespace PatternMatch;
        unsigned count = se.getSmallConstantTripCount(loop);
        if (count < 4 || count > 65535)
            return false;
        SmallVector<Instruction *> ops;
        for (auto &i : bb) {
            if (llvm::any_of(i.users(), [&](User *u) { return cast<Instruction>(u)->getParent() != &bb; }))
                return false;
            if (i.mayHaveSideEffects() || i.mayReadFromMemory()) {
                if (auto *l = dyn_cast<LoadInst>(&i); l ? !l->isSimple() :
                    !isa<StoreInst>(i) || !cast<StoreInst>(i).isSimple())
                    return false;
                ops.push_back(&i);
            }
        }
        if (ops.size() == 11)
            return ringScatter(ops, loop, count);
        if (ops.size() != 9)
            return false;
        for (unsigned k = 0; k < 9; ++k)
            if (isa<StoreInst>(ops[k]) != (k == 3 || k >= 7))
                return false;
        auto *head = cast<LoadInst>(ops[0]), *input = cast<LoadInst>(ops[1]), *base = cast<LoadInst>(ops[2]);
        auto *write = cast<StoreInst>(ops[3]);
        auto *offset = cast<LoadInst>(ops[4]), *size = cast<LoadInst>(ops[5]), *read = cast<LoadInst>(ops[6]);
        auto *output = cast<StoreInst>(ops[7]), *advance = cast<StoreInst>(ops[8]);
        auto *row = dyn_cast<GetElementPtrInst>(base->getPointerOperand());
        auto *data = dyn_cast<GetElementPtrInst>(input->getPointerOperand());
        if (!row || !data || row->getNumIndices() != 1 || data->getNumIndices() != 1 ||
            !loop->isLoopInvariant(row->getPointerOperand()) || !loop->isLoopInvariant(data->getPointerOperand()) ||
            !isa<PHINode>(row->getOperand(1)) || row->getOperand(1) != data->getOperand(1) ||
            wordStride(row, loop, se) != 4 || wordStride(data, loop, se) != 1 ||
            !head->getType()->isIntegerTy(32) || !input->getType()->isFloatTy() || !read->getType()->isFloatTy() ||
            !atWord(head->getPointerOperand(), row, 2) || !atWord(offset->getPointerOperand(), row, 3) ||
            !atWord(size->getPointerOperand(), row, 1) || write->getValueOperand() != input ||
            output->getPointerOperand() != data || output->getValueOperand() != read ||
            advance->getPointerOperand() != head->getPointerOperand())
            return false;
        auto word = [&](Value *v, Value *p) {
            auto *g = dyn_cast<GetElementPtrInst>(v);
            return g && g->getNumIndices() == 1 && g->getPointerOperand() == p &&
                   dl.getTypeAllocSize(g->getSourceElementType()) == 4;
        };
        auto *tail = dyn_cast<GetElementPtrInst>(read->getPointerOperand());
        auto *step = tail ? dyn_cast<GetElementPtrInst>(tail->getPointerOperand()) : nullptr;
        CmpPredicate neg, end;
        Value *next;
        if (!word(write->getPointerOperand(), base) || cast<Instruction>(write->getPointerOperand())->getOperand(1) != head ||
            !step || !word(step, base) || !word(tail, step) ||
            !match(step->getOperand(1), m_NSWSub(m_Specific(head), m_Specific(offset))) ||
            !match(tail->getOperand(1), m_Select(m_ICmp(neg, m_Specific(step->getOperand(1)), m_Zero()),
                                                 m_Specific(size), m_Zero())) || neg != ICmpInst::ICMP_SLT ||
            !match(advance->getValueOperand(), m_Select(m_ICmp(end, m_Value(next), m_Specific(size)),
                                                        m_Zero(), m_Deferred(next))) || end != ICmpInst::ICMP_EQ ||
            !match(next, m_Add(m_Specific(head), m_One())))
            return false;
        // Load DAG1 directly through DAG2. Reading the nonvolatile head again
        // for arithmetic leaves two independent loads before M4 is used.
        cout << "asm volatile(\"I12 = %0; I5 = %1; LCNTR = " << count << ", DO (PC,14) UNTIL LCE;"
             << "I0 = PM(-2,I12); M4 = PM(0,I12); R0 = PM(0,I12); R1 = DM(0,I5); DM(M4,I0) = R1;"
             << "R3 = PM(1,I12); R3 = R0 - R3, R4 = PM(-1,I12); IF LT R3 = R3 + R4; "
             << "R0 = R0 + 1, M4 = R3; COMP(R0,R4); IF EQ R0 = R0 XOR R0; R1 = DM(M4,I0);"
             << "DM(I5,1) = R1; PM(I12,4) = R0;\" : : \"r\"(" << expr(*row) << "+2u),\"r\"(" << expr(*data)
             << ") : \"M4\",\"I0\",\"I12\",\"I5\",\"R0\",\"R1\",\"R3\",\"R4\",\"memory\");\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Eight ordered dot products sharing a gain stream and a wrapped sample
    // index. Keep all sums live across taps, even for external (scalar) data.
    bool wrappedDots(BasicBlock &bb, Loop *loop, ScalarEvolution &se) {
        using namespace PatternMatch;
        unsigned count = se.getSmallConstantTripCount(loop);
        if (count < 4 || count > 65535)
            return false;
        SmallVector<PHINode *> sums;
        SmallVector<LoadInst *> loads;
        for (auto &i : bb) {
            if (auto *p = dyn_cast<PHINode>(&i); p && p->getType()->isFloatTy())
                sums.push_back(p);
            if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple())
                loads.push_back(l);
            else if (i.mayHaveSideEffects() || i.mayReadFromMemory())
                return false;
        }
        if (sums.size() != 8 || loads.size() != 10 || !loads[0]->getType()->isIntegerTy(32))
            return false;
        auto *delay = dyn_cast<PHINode>(loads[0]->getPointerOperand());
        auto *gain = dyn_cast<PHINode>(loads[1]->getPointerOperand());
        if (!delay || !gain || wordStride(delay, loop, se) != 1 || wordStride(gain, loop, se) != 1)
            return false;
        auto *wrap = dyn_cast<GetElementPtrInst>(loads[2]->getPointerOperand());
        auto *start = wrap ? dyn_cast<GetElementPtrInst>(wrap->getPointerOperand()) : nullptr;
        if (!start || start->getNumIndices() != 1 || wrap->getNumIndices() != 1 ||
            dl.getTypeAllocSize(start->getSourceElementType()) != 4 ||
            dl.getTypeAllocSize(wrap->getSourceElementType()) != 4 ||
            !loop->isLoopInvariant(start->getPointerOperand()))
            return false;
        Value *pos, *length, *index = start->getOperand(1);
        CmpPredicate pred;
        if (!match(index, m_NSWSub(m_Value(pos), m_Specific(loads[0]))) ||
            !match(wrap->getOperand(1), m_Select(m_ICmp(pred, m_Specific(index), m_Zero()),
                                                m_Value(length), m_Zero())) ||
            pred != ICmpInst::ICMP_SLT || !length->getType()->isIntegerTy(32) ||
            !loop->isLoopInvariant(pos) || !loop->isLoopInvariant(length))
            return false;
        SmallVector<Value *> results;
        for (unsigned k = 0; k < 8; ++k) {
            auto *sample = loads[k+2];
            auto *add = sums[k]->getIncomingValueForBlock(&bb);
            auto *offset = dyn_cast<SCEVConstant>(se.getMinusSCEV(
                se.getSCEV(sample->getPointerOperand()), se.getSCEV(wrap)));
            if (!offset || offset->getAPInt() != 4*k ||
                !match(add, m_FAdd(m_Specific(sums[k]), m_FMul(m_Specific(loads[1]), m_Specific(sample)))))
                return false;
            results.push_back(add);
        }
        for (auto &i : bb)
            if (!llvm::is_contained(results, &i) && llvm::any_of(i.users(), [&](User *u) {
                    return cast<Instruction>(u)->getParent() != &bb;
                }))
                return false;

        // Pass the live-ins in one frame: the kernel needs 15 data registers.
        // Only F8..F11 can be the left ALU input of a parallel multiply/add.
        cout << "{unsigned a[13];a[0]=" << val(delay) << ";a[1]=" << val(gain) << ";a[2]=" << val(pos)
             << ";a[3]=" << val(length) << ";a[4]=" << val(start->getPointerOperand()) << ";\n";
        for (unsigned k = 0; k < 8; ++k)
            cout << "a[" << k+5 << "]=cpp_bits(" << val(sums[k]) << ");\n";
        cout << "asm volatile(\"I0 = %0; R14 = DM(I0,1); I1 = R14; R14 = DM(I0,1); I5 = R14;"
             << "R5 = DM(I0,1); R6 = DM(I0,1); R13 = DM(I0,1);";
        constexpr unsigned regs[] = {8,9,10,11,1,2,3,7};
        for (auto r : regs)
            cout << "R" << r << " = DM(I0,1);";
        cout << "LCNTR = " << count << ", DO (PC,18) UNTIL LCE; R14 = DM(I1,1);"
             << "R14 = R5 - R14, R0 = DM(I5,1); IF LT R14 = R14 + R6; R14 = R14 + R13; I4 = R14;"
             << "R4 = DM(I4,1); F12 = F0 * F4, R4 = DM(I4,1);"
             << "F12 = F0 * F4, F8 = F8 + F12, R4 = DM(I4,1); F12 = F0 * F4, F9 = F9 + F12, R4 = DM(I4,1);"
             << "F12 = F0 * F4, F10 = F10 + F12, R4 = DM(I4,1); F12 = F0 * F4, F11 = F11 + F12, R4 = DM(I4,1);"
             << "F1 = F1 + F12; F12 = F0 * F4, R4 = DM(I4,1); F2 = F2 + F12; F12 = F0 * F4, R4 = DM(I4,1);"
             << "F3 = F3 + F12; F12 = F0 * F4; F7 = F7 + F12;";
        for (int k = 0; k < 8; ++k)
            cout << "DM(" << k-8 << ",I0) = R" << regs[k] << ";";
        cout << "\" : : \"r\"(a) : \"I0\",\"I1\",\"I4\",\"I5\",";
        for (unsigned r = 0; r < 15; ++r)
            cout << "\"R" << r << "\",";
        cout << "\"memory\");\n";
        for (unsigned k = 0; k < 8; ++k)
            cout << name(results[k]) << "=cpp_float(a[" << k+5 << "]);\n";
        cout << "}\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Interchange a row mix so each column's three sums stay in registers.
    // Visit rows in their original order, including the first add to each seed.
    bool columnMix(ArrayRef<Instruction *> body, unsigned width, Loop *inner, ScalarEvolution &se) {
        using namespace PatternMatch;
        auto *outer = inner->getParentLoop();
        if (body.size() != 14 || width > 31 || !outer || outer->getParentLoop() ||
            outer->getNumBlocks() != 3 || !outer->getExitBlock() ||
            outer->getHeader()->getSingleSuccessor() != inner->getHeader() ||
            inner->getExitBlock() != outer->getLoopLatch() || outer->getExitingBlock() != outer->getLoopLatch())
            return false;
        unsigned rows = se.getSmallConstantTripCount(outer);
        if (rows < 4 || rows > 32)
            return false;
        SmallVector<LoadInst *> gains;
        for (auto *block : outer->blocks()) {
            for (auto &i : *block) {
                if (llvm::any_of(i.users(), [&](User *u) { return !outer->contains(cast<Instruction>(u)); }))
                    return false;
                if (block == inner->getHeader())
                    continue;
                if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && block == outer->getHeader())
                    gains.push_back(l);
                else if (i.mayReadOrWriteMemory() || i.mayHaveSideEffects())
                    return false;
            }
        }
        if (gains.size() != 2)
            return false;
        auto *weights = gains[0]->getPointerOperand();
        auto *table = dyn_cast<GlobalVariable>(getUnderlyingObject(weights));
        if (!table || !table->isConstant() || wordStride(weights, outer, se) != 1)
            return false;
        auto distance = [&](Value *p, Value *q, unsigned words) {
            auto *d = dyn_cast<SCEVConstant>(se.getMinusSCEV(se.getSCEV(p), se.getSCEV(q)));
            return d && d->getAPInt() == 4 * words;
        };
        if (!distance(gains[1]->getPointerOperand(), weights, rows))
            return false;
        Value *input = nullptr, *output[3];
        for (unsigned j = 0; j < 3; ++j) {
            unsigned k = j ? 5*j - 1 : 0;
            auto *x = dyn_cast<LoadInst>(body[k]);
            auto *seed = dyn_cast<LoadInst>(body[k + (j ? 2 : 1)]);
            auto *store = dyn_cast<StoreInst>(body[k + (j ? 4 : 3)]);
            if (!x || !seed || !store || seed->getPointerOperand() != store->getPointerOperand())
                return false;
            if (!j)
                input = x->getPointerOperand();
            output[j] = seed->getPointerOperand();
            auto *result = store->getValueOperand();
            if (x->getPointerOperand() != input || (j ?
                !match(result, m_FAdd(m_Specific(seed), m_FMul(m_Specific(gains[j-1]), m_Specific(x)))) :
                !match(result, m_FAdd(m_Specific(x), m_Specific(seed)))))
                return false;
        }
        const SCEV *source = cast<SCEVAddRecExpr>(se.getSCEV(input))->getStart();
        const SCEV *dest = cast<SCEVAddRecExpr>(se.getSCEV(output[1]))->getStart();
        auto *row = dyn_cast<SCEVAddRecExpr>(source);
        if (!row || row->getLoop() != outer || !row->isAffine() || !se.isLoopInvariant(dest, outer) ||
            row->getStepRecurrence(se) != se.getConstant(row->getStepRecurrence(se)->getType(), 4*width) ||
            !distance(output[2], output[1], width) || !distance(output[0], output[1], 2*width))
            return false;
        // Require disjoint whole rectangles, not just distinct first words.
        auto *gap = dyn_cast<SCEVConstant>(se.getMinusSCEV(dest, row->getStart()));
        if (!gap || (gap->getAPInt().slt(4*width*rows) && gap->getAPInt().sgt(-12*int(width))))
            return false;
        // Rewind the input to the next column, and restart both gain planes.
        cout << "asm volatile(\"I4 = %0; I5 = %1; I0 = %2; LCNTR = " << width << ", DO (PC,14) UNTIL LCE; "
             << "R8 = DM(0,I0); R9 = DM(" << width << ",I0); R10 = DM(" << 2*width << ",I0); LCNTR = " << rows
             << ", DO (PC,5) UNTIL LCE; R4 = DM(I4," << width << "); F10 = F4 + F10, R0 = DM(I5,1); "
             << "F12 = F0 * F4, R0 = DM(" << rows-1 << ",I5); F13 = F0 * F4, F8 = F8 + F12; F9 = F9 + F13; "
             << "MODIFY(I4,-" << width*rows-1 << "); MODIFY(I5,-" << rows << "); DM(" << width
             << ",I0) = R9; DM(" << 2*width << ",I0) = R10; DM(I0,1) = R8;\" : : \"r\"("
             << val(input) << "),\"r\"(" << val(weights) << "),\"r\"(" << val(output[1])
             << ") : \"I4\",\"I5\",\"I0\",\"R0\",\"R4\",\"R8\",\"R9\",\"R10\",\"R12\",\"R13\",\"memory\");\n";
        edge(*outer->getLoopLatch(), outer->getExitBlock());
        return true;
    }

    // A local helper can receive overlapping input/output buffers but separate
    // coefficients. Check whole objects at every call, not just the first word.
    bool separateAtCallers(Value *read, Value *write) {
        auto *a = dyn_cast<Argument>(getUnderlyingObject(read));
        auto *b = dyn_cast<Argument>(getUnderlyingObject(write));
        if (!a || !b || a == b)
            return false;
        auto *f = a->getParent();
        if (!f->hasLocalLinkage() || f->use_empty())
            return false;
        for (auto &use : f->uses()) {
            auto *call = dyn_cast<CallInst>(use.getUser());
            if (!call || !call->isCallee(&use) || call->getFunctionType() != f->getFunctionType())
                return false;
            auto &aa = analyses.getResult<AAManager>(*call->getFunction());
            if (!aa.isNoAlias(MemoryLocation::getBeforeOrAfter(call->getArgOperand(a->getArgNo())),
                              MemoryLocation::getBeforeOrAfter(call->getArgOperand(b->getArgNo()))))
                return false;
        }
        return true;
    }

    // Expose contiguous streams to the backend without reassociating reductions
    // or moving a load past a potentially aliasing store.
    bool floatLoop(BasicBlock &bb, Loop *loop, ScalarEvolution &se) {
        unsigned count = se.getSmallConstantTripCount(loop);
        if (count < 4)
            return false;
        SmallVector<PHINode *, 2> sums;
        unsigned loads = 0;
        bool fixedLoad = false, strided = false, clipped = false;
        SmallVector<Instruction *> body;
        for (auto &i : bb) {
            if (auto *phi = dyn_cast<PHINode>(&i); phi && phi->getType()->isFloatTy()) {
                // Values computed by the body can be copied in any order.
                // Direct phi-to-phi edges would need parallel assignment.
                if (isa<PHINode>(phi->getIncomingValueForBlock(&bb)))
                    return false;
                sums.push_back(phi);
            } else if (isa<LoadInst, StoreInst>(i)) {
                auto *load = dyn_cast<LoadInst>(&i);
                auto *store = dyn_cast<StoreInst>(&i);
                if (load ? !load->isSimple() || !load->getType()->isFloatTy()
                         : !store->isSimple() || !store->getValueOperand()->getType()->isFloatTy())
                    return false;
                loads += load != nullptr;
                auto *ptr = load ? load->getPointerOperand() : store->getPointerOperand();
                if (load && loop->isLoopInvariant(ptr))
                    fixedLoad = true;
                else if (wordStride(ptr, loop, se) != 1)
                    strided = true;
                body.push_back(&i);
            } else if (i.getOpcode() == Instruction::FMul || i.getOpcode() == Instruction::FAdd ||
                       i.getOpcode() == Instruction::FSub) {
                if (!i.getType()->isFloatTy())
                    return false;
                body.push_back(&i);
            } else if (auto *call = dyn_cast<CallInst>(&i)) {
                auto *f = call->getCalledFunction();
                if (!f || !f->isDeclaration() || f->getName() != "fclipf" || call->arg_size() != 2 ||
                    !call->doesNotAccessMemory() || !call->getType()->isFloatTy() ||
                    !loop->isLoopInvariant(call->getArgOperand(1)))
                    return false;
                clipped = true;
                body.push_back(call);
            } else if (!isa<PHINode, GetElementPtrInst, ICmpInst, CondBrInst>(i) &&
                       i.getOpcode() != Instruction::Add && i.getOpcode() != Instruction::Sub &&
                       i.getOpcode() != Instruction::Shl)
                return false;
            if ((!i.getType()->isFloatTy() || isa<PHINode>(i)) && llvm::any_of(i.users(), [&](User *u) {
                    return cast<Instruction>(u)->getParent() != &bb;
                }))
                return false;
        }
        // A repeated frame of invariant values is one contiguous stream even
        // though the individual stores each stride by the channel count.
        if (!loads && sums.empty() && count <= 65535 && body.size() >= 2 && body.size() <= 4) {
            auto *first = dyn_cast<StoreInst>(body.front());
            auto *ptr = first ? dyn_cast<GetElementPtrInst>(first->getPointerOperand()) : nullptr;
            // Equal fills of adjacent planes need one cursor even when the
            // stores visit the planes out of address order. Reject any gap.
            if (ptr && !strided && count * body.size() <= 65535 && loop->isLoopInvariant(first->getValueOperand())) {
                SmallVector<std::pair<int64_t, Value *>, 4> planes;
                for (auto *i : body) {
                    auto *s = dyn_cast<StoreInst>(i);
                    auto *p = s ? dyn_cast<GetElementPtrInst>(s->getPointerOperand()) : nullptr;
                    if (!p || p->getNumIndices() != 1 || p->getOperand(1) != loop->getCanonicalInductionVariable() ||
                        !loop->isLoopInvariant(p->getPointerOperand()) || s->getValueOperand() != first->getValueOperand())
                        return false;
                    auto *offset = dyn_cast<SCEVConstant>(se.getMinusSCEV(se.getSCEV(p), se.getSCEV(ptr)));
                    if (!offset)
                        return false;
                    planes.emplace_back(offset->getAPInt().getSExtValue(), p->getPointerOperand());
                }
                llvm::sort(planes, [](auto a, auto b) { return a.first < b.first; });
                for (unsigned k = 1; k < planes.size(); ++k)
                    if (planes[k].first - planes[k-1].first != 4*count)
                        return false;
                cout << "asm volatile(\"I4 = %0; R0 = %1; LCNTR = " << count * planes.size()
                     << ", DO (PC,1) UNTIL LCE; DM(I4,1) = R0;\" : : \"r\"(" << val(planes.front().second)
                     << "),\"r\"(" << val(first->getValueOperand()) << ") : \"I4\",\"R0\",\"memory\");\n";
                edge(bb, loop->getExitBlock());
                return true;
            }
            if (!ptr || ptr->getNumIndices() != 1 || !isa<PHINode>(ptr->getOperand(1)) ||
                !loop->isLoopInvariant(ptr->getPointerOperand()) || wordStride(ptr, loop, se) != int(body.size()))
                return false;
            for (unsigned k = 0; k < body.size(); ++k) {
                auto *s = dyn_cast<StoreInst>(body[k]);
                if (!s || !loop->isLoopInvariant(s->getValueOperand()) || !atWord(s->getPointerOperand(), ptr, k))
                    return false;
            }
            cout << "asm volatile(\"I4 = %0; LCNTR = " << count << ", DO (PC," << body.size() << ") UNTIL LCE;";
            for (unsigned k = 0; k < body.size(); ++k)
                cout << "DM(I4,1) = %" << k+1 << ";";
            cout << "\" : : \"r\"(" << expr(*ptr) << ")";
            for (auto *i : body)
                cout << ",\"r\"(" << val(cast<StoreInst>(i)->getValueOperand()) << ")";
            cout << " : \"I4\",\"memory\");\n";
            edge(bb, loop->getExitBlock());
            return true;
        }
        if (!loads || (sums.empty() && loads == 1 && !clipped))
            return false;
        // Two independent, ordered reductions over adjacent interleaved words.
        // Stream the next left value alongside the previous right add. Drain
        // the last pair separately so the loop never reads past the buffer.
        if (strided && sums.size() == 2 && loads == 2 && body.size() == 4 && count <= 65535) {
            auto *a = dyn_cast<LoadInst>(body[0]), *b = dyn_cast<LoadInst>(body[2]);
            auto *ptr = a ? dyn_cast<GetElementPtrInst>(a->getPointerOperand()) : nullptr;
            if (!ptr || !b || ptr->getNumIndices() != 1 || !isa<PHINode>(ptr->getOperand(1)) ||
                !loop->isLoopInvariant(ptr->getPointerOperand()) || wordStride(ptr, loop, se) != 2 ||
                !atWord(b->getPointerOperand(), ptr, 1))
                return false;
            for (unsigned k : {1u, 3u}) {
                auto *add = body[k];
                if (add->getOpcode() != Instruction::FAdd || !body[k-1]->hasOneUse() ||
                    add->getOperand(1) != body[k-1] || !llvm::is_contained(sums, add->getOperand(0)) ||
                    cast<PHINode>(add->getOperand(0))->getIncomingValueForBlock(&bb) != add)
                    return false;
            }
            cout << "{float right;asm volatile(\"I4 = %2; I5 = %1; R0 = %3; R1 = %4; R2 = DM(I4,1); LCNTR = " << count-1
                 << ", DO (PC,2) UNTIL LCE; F0 = F0 + F2, R2 = DM(I4,1); F1 = F1 + F2, R2 = DM(I4,1);"
                 << "F0 = F0 + F2, R2 = DM(I4,1); F1 = F1 + F2; %0 = R0; DM(0,I5) = R1;\" : \"=r\"("
                 << name(body[1]) << ") : \"r\"(&right),\"r\"(" << expr(*ptr) << "),\"r\"("
                 << val(body[1]->getOperand(0)) << "),\"r\"(" << val(body[3]->getOperand(0))
                 << ") : \"I4\",\"I5\",\"R0\",\"R1\",\"R2\",\"memory\");" << name(body[3]) << "=right;}\n";
            edge(bb, loop->getExitBlock());
            return true;
        }
        // Interleave or deinterleave a frame. Each channel must advance by
        // the same amount on every iteration, including the last channel.
        Value *src = nullptr, *dst = nullptr;
        bool interleave = false;
        unsigned pitch = 0;
        if (strided) {
            if (!sums.empty() || fixedLoad || loads > 16 || count > 31 || body.size() != 2 * loads)
                return false;
            for (unsigned k = 0; k < loads; ++k) {
                auto *l = dyn_cast<LoadInst>(body[2*k]);
                auto *s = dyn_cast<StoreInst>(body[2*k+1]);
                if (!l || !s || !l->hasOneUse() || s->getValueOperand() != l)
                    return false;
                if (!k) {
                    src = l->getPointerOperand();
                    dst = s->getPointerOperand();
                    interleave = wordStride(src, loop, se) == 1;
                }
                auto channel = [&](Value *ptr, Value *base, bool planar) {
                    auto *delta = dyn_cast<SCEVConstant>(se.getMinusSCEV(se.getSCEV(ptr), se.getSCEV(base)));
                    // Planes can be fields in padded records. The second
                    // channel determines the signed six-bit post-modify.
                    if (planar && k == 1 && delta && delta->getAPInt().isIntN(7))
                        pitch = delta->getAPInt().getZExtValue() / 4;
                    return delta && (!planar || !k || pitch >= count) &&
                           delta->getAPInt() == 4 * k * (planar ? pitch : 1) &&
                           wordStride(ptr, loop, se) == int(planar ? 1 : loads);
                };
                if (!channel(l->getPointerOperand(), src, interleave) ||
                    !channel(s->getPointerOperand(), dst, !interleave))
                    return false;
            }
        }
        for (auto &i : bb)
            if (isa<GetElementPtrInst>(i) || i.getOpcode() == Instruction::Add ||
                i.getOpcode() == Instruction::Sub || i.getOpcode() == Instruction::Shl)
                cout << name(&i) << "=" << expr(i) << ";\n";
        if (strided) {
            // Restore the planar pointer to the next frame with the last
            // post-modify. Preserve load/store order for overlapping buffers.
            cout << "asm volatile(\"I4 = %0; I5 = %1; M4 = " << 1 - int((loads - 1) * pitch)
                 << "; LCNTR = " << count << ", DO (PC, " << 2 * loads << ") UNTIL LCE;";
            for (unsigned k = 0; k < loads; ++k) {
                auto step = k + 1 == loads ? "M4" : to_string(pitch);
                cout << "R0 = DM(I4," << (interleave ? step : "1") << ");DM(I5,"
                     << (interleave ? "1" : step) << ") = R0;";
            }
            cout << "\" : : \"r\"(" << val(src) << "),\"r\"(" << val(dst)
                 << ") : \"I4\",\"I5\",\"R0\",\"M4\",\"memory\");\n";
            edge(bb, loop->getExitBlock());
            return true;
        }
        if (!fixedLoad && sums.empty() && loads == 6 && columnMix(body, count, loop, se))
            return true;
        if (!fixedLoad && sums.size() == 1 && count <= 65535 && loads <= 2 && body.size() == loads + 2) {
            auto *sum = sums.front();
            auto *a = dyn_cast<LoadInst>(body.front());
            auto *b = dyn_cast<LoadInst>(body[loads - 1]);
            auto *mul = body[loads], *add = body.back();
            if (a && b && a->hasNUses(loads == 1 ? 2 : 1) && (a == b || b->hasOneUse()) &&
                mul->getOpcode() == Instruction::FMul && mul->hasOneUse() &&
                mul->getOperand(0) == a && mul->getOperand(1) == b &&
                add->getOpcode() == Instruction::FAdd && add->getOperand(0) == sum &&
                add->getOperand(1) == mul && sum->getIncomingValueForBlock(&bb) == add) {
                dotProduct(count, a->getPointerOperand(), b->getPointerOperand(), sum, add);
                edge(bb, loop->getExitBlock());
                return true;
            }
        }
        if (!fixedLoad && sums.empty())
            pairedUpdate(body, count, loop);
        if (fixedLoad) {
            llvm::erase_if(body, [&](Instruction *i) {
                auto *l = dyn_cast<LoadInst>(i);
                if (!l || !loop->isLoopInvariant(l->getPointerOperand()))
                    return false;
                for (auto &other : bb)
                    if (auto *s = dyn_cast<StoreInst>(&other); s &&
                        !separateAtCallers(l->getPointerOperand(), s->getPointerOperand()))
                        return false;
                cout << name(l) << "=" << expr(*l) << ";\n";
                return true;
            });
        }
        cout << "for(unsigned k=0;k<" << count << ";++k){\n";
        SmallDenseMap<Value *, LoadInst *, 8> available;
        for (auto *i : body) {
            if (auto *s = dyn_cast<StoreInst>(i)) {
                cout << "((float*)" << val(s->getPointerOperand()) << ")[k]=" << val(s->getValueOperand());
                // Within one iteration the shared index cancels. Retain a
                // word only if every possible byte distance excludes [-3,3].
                available.remove_if([&](auto &entry) {
                    auto *delta = se.getMinusSCEV(se.getSCEV(entry.first), se.getSCEV(s->getPointerOperand()));
                    return isa<SCEVCouldNotCompute>(delta) || se.getUnsignedRangeMin(
                        se.getAddExpr(delta, se.getConstant(delta->getType(), 3))).ult(7);
                });
            } else if (auto *l = dyn_cast<LoadInst>(i); l && !loop->isLoopInvariant(l->getPointerOperand())) {
                auto *p = l->getPointerOperand();
                if (auto *prior = available.lookup(p))
                    cout << name(i) << "=" << name(prior);
                else {
                    cout << name(i) << "=((float*)" << val(p) << ")[k]";
                    available[p] = l;
                }
            } else
                cout << name(i) << "=" << expr(*i);
            cout << ";\n";
        }
        for (auto *sum : sums)
            cout << name(sum) << "=" << val(sum->getIncomingValueForBlock(&bb)) << ";\n";
        cout << "}\n";
        // The counted loop runs at least once. Export its final accumulator
        // instead of keeping a second live copy of each update across the loop.
        for (auto *sum : sums) {
            auto *update = dyn_cast<Instruction>(sum->getIncomingValueForBlock(&bb));
            if (update && update->getParent() == &bb && update->isUsedOutsideOfBlock(&bb))
                cout << name(update) << "=" << name(sum) << ";\n";
        }
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Write through a delay line, then apply an ordered gain ramp to its output.
    bool delayRamp(BasicBlock &bb, BasicBlock *body, Loop *loop, PHINode *idx, Value *bound) {
        using namespace PatternMatch;
        auto *count = dyn_cast<ConstantInt>(bound);
        if (!count || count->getZExtValue() < 4 || count->getZExtValue() > 65535)
            return false;
        SmallVector<LoadInst *> loads;
        SmallVector<StoreInst *> stores;
        for (auto *block : loop->blocks()) {
            for (auto &i : *block) {
                if (llvm::any_of(i.users(), [&](User *u) { return !loop->contains(cast<Instruction>(u)); }))
                    return false;
                if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && l->getType()->isFloatTy())
                    loads.push_back(l);
                else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple())
                    stores.push_back(s);
                else if (i.mayHaveSideEffects() || i.mayReadFromMemory())
                    return false;
            }
        }
        if (loads.size() != 2 || stores.size() != 2 || stores[0]->getValueOperand() != loads[0] ||
            !stores[0]->comesBefore(loads[1]))
            return false;
        auto word = [&](Value *p) -> GetElementPtrInst * {
            auto *g = dyn_cast<GetElementPtrInst>(p);
            return g && g->getNumIndices() == 1 && dl.getTypeAllocSize(g->getSourceElementType()) == 4 &&
                   loop->isLoopInvariant(g->getPointerOperand()) ? g : nullptr;
        };
        auto *in = word(loads[0]->getPointerOperand()), *out = word(stores[1]->getPointerOperand());
        auto *write = word(stores[0]->getPointerOperand()), *read = word(loads[1]->getPointerOperand());
        if (!in || !out || !write || !read || in->getOperand(1) != idx || out->getOperand(1) != idx ||
            write->getPointerOperand() != read->getPointerOperand())
            return false;
        Value *step, *gain, *next;
        if (!match(stores[1]->getValueOperand(), m_FMul(m_Value(next), m_Specific(loads[1]))) ||
            !match(next, m_FAdd(m_Value(step), m_Value(gain))) || !loop->isLoopInvariant(step) ||
            !isa<PHINode>(gain) || cast<PHINode>(gain)->getParent() != &bb ||
            cast<PHINode>(gain)->getIncomingValueForBlock(body) != next)
            return false;
        ConstantInt *limit = nullptr;
        for (auto *g : {write, read}) {
            auto *p = dyn_cast<PHINode>(g->getOperand(1));
            CmpPredicate pred;
            ConstantInt *last;
            if (!g->isInBounds() || dl.getIndexTypeSizeInBits(g->getType()) != 32 ||
                !p || p->getParent() != &bb || !p->getType()->isIntegerTy(32) ||
                !match(p->getIncomingValueForBlock(body),
                       m_Select(m_ICmp(pred, m_Specific(p), m_ConstantInt(last)), m_Zero(),
                                m_Add(m_Specific(p), m_One()))) || pred != ICmpInst::ICMP_SGT ||
                last->isMaxValue(true) || (limit && limit != last))
                return false;
            limit = last;
        }
        // The DAG captures the old indices in parallel with the increments.
        // Inbounds 32-bit byte offsets require 4*index to fit signed i32, so
        // comparing index+1 against limit+1 cannot overflow on either side.
        cout << "asm volatile(\"I4 = %0; I5 = %1; I0 = %2; R0 = %3; R1 = %4; R2 = %5; R3 = %6; R4 = "
             << limit->getSExtValue() + 1 << "; LCNTR = " << count->getZExtValue() << ", DO (PC,9) UNTIL LCE;"
             << "R0 = R0 + 1, M4 = R0; R1 = R1 + 1, M0 = R1; COMP(R0,R4), R5 = DM(I4,M6);"
             << "IF GT R0 = R0 XOR R0; F2 = F3 + F2, DM(M4,I0) = R5; COMP(R1,R4), R5 = DM(M0,I0);"
             << "IF GT R1 = R1 XOR R1; F5 = F2 * F5; DM(I5,M6) = R5;\" : : \"r\"(" << val(in->getPointerOperand())
             << "),\"r\"(" << val(out->getPointerOperand()) << "),\"r\"(" << val(write->getPointerOperand())
             << "),\"r\"(" << val(write->getOperand(1)) << "),\"r\"(" << val(read->getOperand(1))
             << "),\"r\"(" << val(gain) << "),\"r\"(" << val(step)
             << ") : \"I4\",\"I5\",\"I0\",\"M0\",\"M4\",\"R0\",\"R1\",\"R2\",\"R3\",\"R4\",\"R5\",\"memory\");\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    bool countedLoop(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        auto *body = branch->getSuccessor(1);
        auto *cmp = dyn_cast<ICmpInst>(branch->getCondition());
        bool post = body == &bb;
        if (loop->getHeader() != &bb || loop->getLoopLatch() != body ||
            branch->getSuccessor(0) != loop->getExitBlock() ||
            (!post && (body->getSinglePredecessor() != &bb || body->getSingleSuccessor() != &bb)) ||
            !cmp || !cmp->hasOneUse() || cmp->getPredicate() != ICmpInst::ICMP_EQ ||
            !loop->isLoopInvariant(cmp->getOperand(1)))
            return false;
        auto *idx = loop->getCanonicalInductionVariable();
        if (!idx || !idx->getType()->isIntegerTy(32))
            return false;
        auto *inc = cast<BinaryOperator>(idx->getIncomingValueForBlock(body));
        // A post-test against zero could only exit by wrapping the increment.
        if (cmp->getOperand(0) != (post ? cast<Value>(inc) : idx) || (post && !inc->hasNoUnsignedWrap()))
            return false;
        if (llvm::range_size(bb.phis()) == 4 && (post || bb.size() == 6))
            return delayRamp(bb, body, loop, idx, cmp->getOperand(1));

        // peak = x > peak ? x : peak, optionally with x = fabsf(*p).
        // Retain the ordered comparison and the original winner on ties and NaNs.
        if (!post && bb.size() != 4)
            return false;
        auto *peak = dyn_cast<PHINode>(&bb.front());
        if (peak == idx)
            peak = dyn_cast<PHINode>(idx->getNextNode());
        if (!peak || !peak->getType()->isFloatTy())
            return false;
        auto *pick = dyn_cast<SelectInst>(peak->getIncomingValueForBlock(body));
        auto *gt = pick ? dyn_cast<FCmpInst>(pick->getCondition()) : nullptr;
        if (!gt || gt->getPredicate() != FCmpInst::FCMP_OGT || gt->getOperand(1) != peak ||
            pick->getFalseValue() != peak || pick->getTrueValue() != gt->getOperand(0))
            return false;
        Value *sample = pick->getTrueValue();
        auto *abs = dyn_cast<CallInst>(sample);
        if (abs) {
            auto *f = abs->getCalledFunction();
            if (!f || !f->isDeclaration() || !abs->doesNotAccessMemory() || !abs->doesNotThrow() ||
                !abs->willReturn() || abs->arg_size() != 1 ||
                (f->getName() != "fabsf" && f->getIntrinsicID() != Intrinsic::fabs))
                return false;
            sample = abs->getArgOperand(0);
        }
        auto *load = dyn_cast<LoadInst>(sample);
        auto *ptr = load ? dyn_cast<GetElementPtrInst>(load->getPointerOperand()) : nullptr;
        if (!ptr || !load->isSimple() || !load->getType()->isFloatTy() || ptr->getNumIndices() != 1 ||
            ptr->getOperand(1) != idx || dl.getTypeAllocSize(ptr->getSourceElementType()) != 4 ||
            !loop->isLoopInvariant(ptr->getPointerOperand()))
            return false;
        for (auto &i : *body) {
            if (&i != ptr && &i != load && &i != abs && &i != gt && &i != pick && &i != inc &&
                &i != peak && &i != idx && &i != cmp && &i != body->getTerminator())
                return false;
            if (&i != pick && llvm::any_of(i.users(), [&](User *u) {
                    return !loop->contains(cast<Instruction>(u));
                }))
                return false;
        }

        auto n = val(cmp->getOperand(1));
        auto *count = dyn_cast<ConstantInt>(cmp->getOperand(1));
        // LCNTR=0 would wrap around. Do not read even the first word then.
        cout << "if(" << n << "){asm volatile(\"I4 = %1; R0 = %2; ";
        bool pipeline = abs && count && count->getZExtValue() >= 4 && count->getZExtValue() <= 65535;
        if (pipeline) {
            // Load the next word alongside ABS, then drain without reading past the block.
            cout << "R1 = DM(I4,M6); LCNTR = " << count->getZExtValue() - 1
                 << ", DO (PC, 3) UNTIL LCE; F2 = ABS F1, R1 = DM(I4,M6);"
                    "COMP(F0,F2); IF LT R0 = R2; F2 = ABS F1; COMP(F0,F2); IF LT R0 = R2;";
        } else {
            cout << "LCNTR = %3, DO (PC, " << (abs ? 4 : 3) << ") UNTIL LCE; R1 = DM(I4,M6);"
                 << (abs ? "F1 = ABS F1;" : "") << "COMP(F0,F1); IF LT R0 = R1;";
        }
        cout << " %0 = R0;\" : \"=r\"(" << name(post ? cast<Instruction>(pick) : peak)
             << ") : \"r\"(" << val(ptr->getPointerOperand()) << "),\"r\"(" << val(peak) << ")";
        if (!pipeline)
            cout << ",\"r\"(" << n << ")";
        cout << " : \"I4\",\"R0\",\"R1\"," << (pipeline ? "\"R2\"," : "") << "\"memory\");}\n";
        if (!post)
            cout << name(idx) << "=" << n << ";\n";
        edge(bb, branch->getSuccessor(0));
        return true;
    }

    // Keep loads and stores in order even when the two buffers alias.
    bool transferLoop(BasicBlock &bb) {
        auto *branch = dyn_cast<CondBrInst>(bb.getTerminator());
        if (!branch)
            return false;
        auto *loop = analyses.getResult<LoopAnalysis>(*bb.getParent()).getLoopFor(&bb);
        if (!loop || !loop->getExitBlock())
            return false;
        if (countedLoop(bb, loop, branch) || ringGather(bb, loop, branch))
            return true;
        if (loop->getNumBlocks() != 1)
            return false;
        if (branch->getSuccessor(0) != &bb && branch->getSuccessor(1) != &bb)
            return false;
        auto &se = analyses.getResult<ScalarEvolutionAnalysis>(*bb.getParent());
        bool small = bb.getParent()->hasOptSize();
        if (floatLoop(bb, loop, se) || wrappedDots(bb, loop, se) || ringExchange(bb, loop, se))
            return true;
        LoadInst *load = nullptr;
        StoreInst *store = nullptr;
        for (auto &i : bb) {
            if (llvm::any_of(i.users(), [&](User *u) { return cast<Instruction>(u)->getParent() != &bb; }))
                return false;
            if (auto *l = dyn_cast<LoadInst>(&i)) {
                if (load || store || !l->isSimple() || !l->hasOneUse())
                    return false;
                load = l;
            } else if (auto *s = dyn_cast<StoreInst>(&i)) {
                if (store || !s->isSimple())
                    return false;
                store = s;
            } else if (!isa<PHINode, GetElementPtrInst, BinaryOperator, SIToFPInst, ICmpInst, CondBrInst>(i))
                return false;
        }
        if (!store)
            return false;
        Value *data = store->getValueOperand(), *scale = nullptr;
        // A post-tested unit-stride clear executes at least once. The runtime
        // uses a scalar hardware loop for external memory on the 2137x.
        if (!load && isa<Constant>(data) && cast<Constant>(data)->isNullValue() &&
            (data->getType()->isIntegerTy(32) || data->getType()->isFloatTy()) &&
            wordStride(store->getPointerOperand(), loop, se) == 1) {
            auto *cmp = dyn_cast<ICmpInst>(branch->getCondition());
            auto *inc = cmp ? dyn_cast<BinaryOperator>(cmp->getOperand(0)) : nullptr;
            auto *idx = inc ? dyn_cast<PHINode>(inc->getOperand(0)) : nullptr;
            auto *ptr = dyn_cast<GetElementPtrInst>(store->getPointerOperand());
            bool untilEqual = cmp && cmp->getPredicate() == ICmpInst::ICMP_EQ &&
                              branch->getSuccessor(1) == &bb && !se.getSmallConstantTripCount(loop);
            if (idx && idx->getParent() == &bb && idx->getType()->isIntegerTy(32) &&
                idx->getIncomingValueForBlock(&bb) == inc && inc->getOpcode() == Instruction::Add &&
                inc->hasNoSignedWrap() && isa<ConstantInt>(inc->getOperand(1)) &&
                cast<ConstantInt>(inc->getOperand(1))->isOne() &&
                (untilEqual || (cmp->getPredicate() == ICmpInst::ICMP_SLT && branch->getSuccessor(0) == &bb)) &&
                loop->isLoopInvariant(cmp->getOperand(1)) && ptr && ptr->getNumIndices() == 1 &&
                ptr->getOperand(1) == idx && loop->isLoopInvariant(ptr->getPointerOperand())) {
                auto end = val(cmp->getOperand(1)), start = val(idx);
                // With a non-wrapping increment the equality exit is reachable
                // only for end > start. Keep constant fills on the inline path.
                cout << "memset(" << expr(*ptr) << ",0,";
                if (!untilEqual)
                    cout << "(int)" << start << "<(int)" << end << "?";
                cout << end << "-" << start << (untilEqual ? ");\n" : ":1u);\n");
                edge(bb, loop->getExitBlock());
                return true;
            }
        }
        // In-place strided gains keep the original operand order and finish
        // each store before the next load, including for negative strides.
        if (auto *mul = dyn_cast<BinaryOperator>(data); load && mul && mul->getOpcode() == Instruction::FMul &&
            mul->getType()->isFloatTy() && load->getPointerOperand() == store->getPointerOperand()) {
            auto *ptr = dyn_cast<GetElementPtrInst>(load->getPointerOperand());
            unsigned side = mul->getOperand(0) == load ? 0 : 1;
            auto *factor = mul->getOperand(1-side);
            int stride = wordStride(load->getPointerOperand(), loop, se);
            unsigned n = se.getSmallConstantTripCount(loop);
            if (ptr && ptr->getNumIndices() == 1 && isa<PHINode>(ptr->getOperand(1)) &&
                loop->isLoopInvariant(ptr->getPointerOperand()) && mul->getOperand(side) == load &&
                loop->isLoopInvariant(factor) && stride && stride != 1 && n >= 4 && n <= 65535) {
                cout << "asm volatile(\"I4 = %0; LCNTR = " << n << ", DO (PC,3) UNTIL LCE;"
                     << "R0 = DM(0,I4); F0 = " << (side ? "%F1 * F0" : "F0 * %F1")
                     << "; DM(I4," << stride << ") = R0;\" : : \"r\"(" << expr(*ptr) << "),\"r\"("
                     << val(factor) << ") : \"R0\",\"I4\",\"memory\");\n";
                edge(bb, loop->getExitBlock());
                return true;
            }
        }
        if (auto *mul = dyn_cast<BinaryOperator>(data); mul && mul->getOpcode() == Instruction::FMul &&
            mul->getType()->isFloatTy() && mul->hasOneUse() && loop->isLoopInvariant(mul->getOperand(1))) {
            scale = mul->getOperand(1);
            data = mul->getOperand(0);
        }
        auto *conversion = dyn_cast<SIToFPInst>(data);
        if (small && (scale || (conversion && !bb.getParent()->hasFnAttribute(Attribute::Hot))))
            return false;
        if (conversion && conversion->getType()->isFloatTy() && conversion->hasOneUse())
            data = conversion->getOperand(0);
        if ((!data->getType()->isIntegerTy(32) && !data->getType()->isFloatTy()) ||
            (load ? data != load : !loop->isLoopInvariant(data) || conversion || scale))
            return false;
        auto *count = se.getBackedgeTakenCount(loop);
        if (isa<SCEVCouldNotCompute>(count))
            return false;
        auto range = se.getUnsignedRange(count);
        if (!range.isSingleElement())
            return false;
        auto n = range.getSingleElement()->getLimitedValue(32) + 1;
        if (n < 4 || n > 32)
            return false;
        int out = wordStride(store->getPointerOperand(), loop, se);
        int in = load ? wordStride(load->getPointerOperand(), loop, se) : 0;
        // A ping-pong buffer toggles a bank bit in the index. Post-modify
        // only when the entire transfer stays below the next bank boundary.
        if (conversion && !in) {
            using namespace PatternMatch;
            auto *p = dyn_cast<GetElementPtrInst>(load->getPointerOperand());
            Value *index;
            uint64_t mask;
            if (!p || p->getNumIndices() != 1 || !loop->isLoopInvariant(p->getPointerOperand()) ||
                dl.getTypeAllocSize(p->getSourceElementType()) != 4 || !p->getOperand(1)->getType()->isIntegerTy(32) ||
                !match(p->getOperand(1), m_Xor(m_Value(index), m_ConstantInt(mask))) || !isPowerOf2_64(mask))
                return false;
            auto *r = dyn_cast<SCEVAddRecExpr>(se.getSCEV(index));
            if (!r || r->getLoop() != loop || !r->isAffine())
                return false;
            auto *s = dyn_cast<SCEVConstant>(r->getStepRecurrence(se));
            if (!s || !s->getAPInt().isSignedIntN(6) || !s->getAPInt().isStrictlyPositive())
                return false;
            in = s->getAPInt().getZExtValue();
            auto *offset = se.getURemExpr(r->getStart(), se.getConstant(index->getType(), mask));
            if (se.getUnsignedRangeMax(offset).getZExtValue() + (n - 1) * in >= mask)
                return false;
        }
        if (!out || (load && !in))
            return false;
        for (auto &i : bb)
            if (isa<GetElementPtrInst, BinaryOperator>(i) && &i != store->getValueOperand())
                cout << name(&i) << "=" << expr(i) << ";\n";
        if (scale && !conversion && in == 1 && load->getPointerOperand() == store->getPointerOperand()) {
            pipeline(n, load->getPointerOperand(), store->getPointerOperand(), scale, nullptr, false);
            edge(bb, loop->getExitBlock());
            return true;
        }
        // FLOAT BY is exact for powers of two if every nonzero i32 stays normal.
        int exponent = INT_MIN;
        if (conversion && isa_and_nonnull<ConstantFP>(scale))
            exponent = cast<ConstantFP>(scale)->getValueAPF().getExactLog2();
        bool scaledFloat = exponent >= -126 && exponent <= 96;
        unsigned rows = !small && !conversion && !scale && (!load || in == out) ? transferRows(loop, se, load, store) : 0;
        // Short top-level copies can use caller-saved I12 instead of saving
        // I5 across the whole helper. Keep both memory operations scalar.
        bool pm = small && load && !conversion && !scale && in == 1 && out == 1 &&
                  !loop->getParentLoop() && bb.getParent()->hasFnAttribute(Attribute::Hot) &&
                  bb.getParent()->hasLocalLinkage() && isa<Argument>(getUnderlyingObject(load->getPointerOperand()));
        auto *reader = pm ? "I12" : "I5";
        cout << "asm volatile(\"I4 = %0; " << (load ? reader : "R0") << " = %1;";
        // Counter DO uses a PC-relative last instruction (PGR 4-46, 10-18).
        // The tail contains no control transfers (PGR 4-55..4-56).
        if (small) {
            cout << "LCNTR = " << n << ", DO (PC, " << (conversion ? 4 : load ? 2 : 1) << ") UNTIL LCE;";
            n = 1;
        } else if (rows)
            cout << "M4 = " << 1 - (int(n) - 1) * out << "; LCNTR = " << rows << ", DO (PC, "
                 << n * (load ? 2 : 1) << ") UNTIL LCE;";
        for (unsigned k = 0; k < n; ++k) {
            bool last = rows && k + 1 == n;
            if (load)
                cout << (pm ? "R0 = PM(I12," : "R0 = DM(I5,") << (last ? "M4" : to_string(in)) << ");";
            if (conversion)
                cout << (scaledFloat ? "F0 = FLOAT R0 BY %2;" : "F0 = FLOAT R0;");
            if (small && conversion)
                cout << "F0 = RND F0;";
            if (scale && !scaledFloat)
                cout << "F0 = F0 * %F2;";
            cout << "DM(I4," << (last ? "M4" : to_string(out)) << ") = R0;";
        }
        cout << "\" : : \"r\"(" << val(store->getPointerOperand()) << "),\"r\"("
             << val(load ? load->getPointerOperand() : data) << ")";
        if (scale)
            cout << ",\"r\"(" << (scaledFloat ? to_string(exponent) : val(scale)) << ")";
        cout << " : \"R0\",\"I4\",\"" << reader << "\"," << (rows ? "\"M4\"," : "") << "\"memory\");\n";
        if (rows)
            loop = loop->getParentLoop();
        edge(*loop->getExitingBlock(), loop->getExitBlock());
        return true;
    }

    // A piecewise filter can read the same threshold in its prologue and
    // sample loop. Ignore state writes that only happen on the way out.
    void reuseEntryLoads(Function &f) {
        if (!f.hasLocalLinkage())
            return;
        auto &loops = analyses.getResult<LoopAnalysis>(f);
        bool changed = false;
        for (auto &i : f.getEntryBlock()) {
            auto *first = dyn_cast<LoadInst>(&i);
            if (!first || !first->isSimple() || !first->getType()->isFloatTy())
                continue;
            auto *ptr = first->getPointerOperand();
            if (!isa<Argument>(ptr))
                continue;
            for (auto *u : make_early_inc_range(ptr->users())) {
                auto *load = dyn_cast<LoadInst>(u);
                if (!load || !load->isSimple() || load->getType() != first->getType() ||
                    !loops.getLoopFor(load->getParent()))
                    continue;
                if (llvm::any_of(instructions(f), [&](Instruction &op) {
                        if (!op.mayWriteToMemory())
                            return false;
                        auto *store = dyn_cast<StoreInst>(&op);
                        return (!store || !store->isSimple() || !separateAtCallers(ptr, store->getPointerOperand())) &&
                               isPotentiallyReachable(&op, load);
                    }))
                    continue;
                load->replaceAllUsesWith(first);
                load->eraseFromParent();
                changed = true;
            }
        }
        if (changed)
            analyses.invalidate(f, PreservedAnalyses::none());
    }

    // Across a branchy in-place transform, carrying both the index and the
    // current sample address can spill the latter on every path to the store.
    bool useCursor(Loop *loop) {
        auto *pre = loop->getLoopPreheader(), *latch = loop->getLoopLatch();
        auto *idx = loop->getCanonicalInductionVariable();
        if (!pre || !latch || latch == loop->getHeader() || !idx || !idx->hasNUses(2) ||
            !idx->getType()->isIntegerTy(32))
            return false;
        auto *inc = cast<Instruction>(idx->getIncomingValueForBlock(latch));
        auto *br = dyn_cast<CondBrInst>(latch->getTerminator());
        auto *cmp = br ? dyn_cast<ICmpInst>(br->getCondition()) : nullptr;
        auto *count = cmp ? dyn_cast<ConstantInt>(cmp->getOperand(1)) : nullptr;
        if (!count || count->isZero() || !count->getValue().isIntN(29) || cmp->getParent() != latch ||
            !cmp->isEquality() || cmp->getOperand(0) != inc || !inc->hasNUses(2))
            return false;
        auto *addr = dyn_cast<GetElementPtrInst>(*llvm::find_if(idx->users(), [inc](User *u) { return u != inc; }));
        if (!addr || addr->getParent() != loop->getHeader() || addr->getNumIndices() != 1 ||
            !addr->isInBounds() || dl.getTypeAllocSize(addr->getSourceElementType()) != 4 ||
            !isa<Argument>(addr->getPointerOperand()))
            return false;
        auto *base = addr->getPointerOperand();
        auto *cursor = PHINode::Create(base->getType(), 2, "", idx->getIterator());
        auto *ty = addr->getSourceElementType();
        auto *end = IRBuilder<>(pre->getTerminator()).CreateGEP(ty, base, count);
        auto *next = IRBuilder<>(cmp).CreateConstGEP1_32(ty, cursor, 1);
        cursor->addIncoming(base, pre);
        cursor->addIncoming(next, latch);
        addr->replaceAllUsesWith(cursor);
        cmp->setOperand(0, next);
        cmp->setOperand(1, end);
        addr->eraseFromParent();
        idx->removeIncomingValue(latch);
        inc->eraseFromParent();
        idx->eraseFromParent();
        return true;
    }

    // Only pay for priming and draining in nested loops. The bridge's
    // memcpy counts words, and unlike memmove its ranges cannot overlap.
    bool pipelineCopy(CallInst &c) {
        auto *fn = c.getCalledFunction();
        if (!fn || !fn->isDeclaration() || fn->getName() != "memcpy" || c.arg_size() != 3 ||
            !c.use_empty() || analyses.getResult<LoopAnalysis>(*c.getFunction()).getLoopDepth(c.getParent()) < 2)
            return false;
        auto *n = dyn_cast<ConstantInt>(c.getArgOperand(2));
        if (!n || n->getLimitedValue() < 4 || n->getLimitedValue() > 32)
            return false;
        // Type 1 transfers store the old R0 while loading its successor (PGR 9-4..9-7).
        cout << "asm volatile(\"I4 = %0; I13 = %1; R0 = DM(I4,M6); LCNTR = " << n->getZExtValue() - 1
             << ", DO (PC,1) UNTIL LCE; R0 = DM(I4,M6), PM(I13,M14) = R0; PM(I13,1) = R0;\""
             << " : : \"r\"(" << val(c.getArgOperand(1)) << "),\"r\"(" << val(c.getArgOperand(0))
             << ") : \"I4\",\"I13\",\"R0\",\"memory\");\n";
        return true;
    }

    void function(Function &f) {
        reuseEntryLoads(f);
        bool changed = false;
        for (auto *loop : analyses.getResult<LoopAnalysis>(f).getLoopsInPreorder())
            changed |= useCursor(loop);
        if (changed)
            analyses.invalidate(f, PreservedAnalyses::none());
        // LLVM can reorder and merge translation units. Bound each explicit
        // preference to its own definition in the generated C unit.
        bool speed = f.hasFnAttribute(Attribute::Hot);
        bool space = f.hasFnAttribute(Attribute::MinSize);
        if (speed || space)
            cout << "#pragma optimize_for_" << (speed ? "speed" : "space") << "\n";
        signature(f, name(&f));
        cout << "{\n";
        for (auto &i : instructions(f)) {
            if (isa<CmpInst>(i) && i.hasOneUse())
                continue;
            if (auto *a = dyn_cast<AllocaInst>(&i)) {
                if (!a->isStaticAlloca())
                    unsupported(a);
                // Stack slots are word-aligned. Reserve enough slack to round
                // up inside the slot without moving the stack pointer.
                auto mask = (a->getAlign().value() - 1) / 4;
                cout << "unsigned buf" << name(a) << "["
                     << (a->getAllocationSize(dl)->getFixedValue() + 3) / 4 + mask << "];\n";
                cout << "unsigned " << name(a) << "=";
                if (mask)
                    cout << "((unsigned)buf" << name(a) << "+" << mask << "u)&~" << mask << "u";
                else
                    cout << "(unsigned)buf" << name(a);
                cout << ";\n";
            } else if (!i.getType()->isVoidTy())
                cout << type(i.getType()) << " " << name(&i) << ";\n";
        }
        for (auto &bb : f) {
            cout << name(&bb) << ":;\n";
            if (transferLoop(bb))
                continue;
            SmallPtrSet<Instruction *, 16> skip;
            DenseMap<Instruction *, SmallVector<Chain>> runs;
            for (auto it = bb.begin(); it != bb.end(); ++it) {
                auto &i = *it;
                if (auto match = runs.find(&i); match != runs.end()) {
                    auto &run = match->second;
                    auto &c = run.front();
                    pipeline(run.size(), c.load->getPointerOperand(), c.store->getPointerOperand(),
                             c.scale->getOperand(1), c.gain->getOperand(1), false);
                }
                if (skip.contains(&i))
                    continue;
                if (auto *c = dyn_cast<CallInst>(&i); c && !space && pipelineCopy(*c))
                    continue;
                if (!f.hasOptSize() && (isa<LoadInst>(i) || i.getOpcode() == Instruction::Add)) {
                    if (auto *end = ringTransfer(&i)) {
                        it = end->getIterator();
                        continue;
                    }
                }
                if (auto *load = dyn_cast<LoadInst>(&i)) {
                    if (!f.hasOptSize()) {
                        if (auto *end = rowDot(load)) {
                            it = end->getIterator();
                            continue;
                        }
                        if (onePole(load, skip) || vectorStream(load, skip) || stereoTransfer(load, skip))
                            continue;
                        auto run = scaledRun(load);
                        if (!run.empty()) {
                            for (auto &c : run) {
                                skip.insert(c.load);
                                skip.insert(c.scale);
                                skip.insert(c.gain);
                                skip.insert(c.store);
                            }
                            auto *last = run.back().store;
                            runs[last] = std::move(run);
                            continue;
                        }
                    }
                    if (auto *end = stream(load)) {
                        it = end->getIterator();
                        continue;
                    }
                }
                if (isa<CmpInst>(i) && i.hasOneUse())
                    continue;
                if (isa<PHINode, AllocaInst>(i))
                    continue;
                if (isa<CondBrInst, UncondBrInst>(i)) {
                    if (auto *b = dyn_cast<CondBrInst>(&i)) {
                        if (negativeWrap(*b))
                            continue;
                        cout << "if(" << branchCondition(b->getCondition()) << ")";
                    }
                    edge(bb, i.getSuccessor(0));
                    if (isa<CondBrInst>(i))
                        edge(bb, i.getSuccessor(1));
                } else if (auto *s = dyn_cast<SwitchInst>(&i)) {
                    cout << "switch(" << val(s->getCondition()) << "){\n";
                    for (auto c : s->cases()) {
                        cout << "case " << val(c.getCaseValue()) << ":";
                        edge(bb, c.getCaseSuccessor());
                    }
                    cout << "default:";
                    edge(bb, s->getDefaultDest());
                    cout << "}\n";
                } else if (auto *r = dyn_cast<ReturnInst>(&i)) {
                    cout << "return " << (r->getReturnValue() ? val(r->getReturnValue()) : "")
                         << ";\n";
                } else if (auto *c = dyn_cast<CallInst>(&i); c && c->isInlineAsm()) {
                    auto *a = cast<InlineAsm>(c->getCalledOperand());
                    auto text = a->getAsmString().trim();
                    text.consume_back(";");
                    auto [dst, src] = text.split('=');
                    if (!c->arg_empty())
                        unsupported(c);
                    if (c->getType()->isVoidTy() && text.trim().equals_insensitive("nop"))
                        cout << "__builtin_nop();\n";
                    else if (c->getType()->isIntegerTy(32) && dst.trim() == "$0" &&
                             src.trim().equals_insensitive("EMUCLK"))
                        // Low word of the emulation cycle counter (PGR A-31).
                        cout << "asm volatile(\"%0 = EMUCLK;\" : \"=r\"(" << name(c) << "));\n";
                    else
                        unsupported(c);
                } else if (isa<UnreachableInst>(i))
                    cout << "for(;;){}\n";
                else {
                    if (!i.getType()->isVoidTy())
                        cout << name(&i) << "=";
                    cout << expr(i) << ";\n";
                }
            }
        }
        cout << "}\n";
        if (speed || space)
            cout << "#pragma optimize_as_cmd_line\n";
    }

    void init(Constant *c) {
        if (auto *i = dyn_cast<ConstantInt>(c); i && i->getBitWidth() == 64) {
            auto bits = i->getZExtValue();
            cout << uint32_t(bits) << "u," << (bits >> 32) << "u,";
            return;
        }
        if (isa<ConstantAggregateZero, UndefValue>(c)) {
            for (unsigned i = 0; i < dl.getTypeAllocSize(c->getType()); i += 4)
                cout << "0,";
        } else if (auto *f = dyn_cast<ConstantFP>(c))
            cout << f->getValueAPF().bitcastToAPInt().getZExtValue() << "u,";
        else if (auto *seq = dyn_cast<ConstantDataSequential>(c)) {
            for (unsigned i = 0; i < seq->getNumElements(); ++i)
                init(seq->getElementAsConstant(i));
        } else if (isa<ConstantAggregate>(c)) {
            for (auto &op : c->operands())
                init(cast<Constant>(op.get()));
        } else
            cout << val(c) << ",";
    }

    void emit(Module &m) {
        if (auto *annotations = m.getNamedGlobal("llvm.global.annotations")) {
            for (auto &entry : annotations->getInitializer()->operands()) {
                auto *record = cast<ConstantStruct>(entry.get());
                auto *fn = dyn_cast<Function>(record->getOperand(0));
                StringRef tag;
                if (!fn || !getConstantStringInfo(record->getOperand(1), tag) || tag != "sharc.interrupt" ||
                    !fn->arg_empty() || !fn->getReturnType()->isVoidTy())
                    unsupported(record);
                fn->addFnAttr(tag);
            }
            annotations->eraseFromParent();
        }
        cout << R"(
// SPDX-License-Identifier: MIT
static inline float cpp_float(unsigned x){union {unsigned u;float f;} a;a.u=x;return a.f;}
static inline unsigned cpp_bits(float x){union {unsigned u;float f;} a;a.f=x;return a.u;}
unsigned malloc(unsigned); void free(unsigned);
unsigned memcpy(unsigned,unsigned,unsigned) __attribute__((sharc_block));
unsigned memmove(unsigned,unsigned,unsigned);
unsigned memset(unsigned,unsigned,unsigned);
)";
        for (auto &f : m)
            if (!f.isIntrinsic()) {
                if (f.isDeclaration() && (f.getName() == "frecipsf" || f.getName() == "frsqrtsf")) {
                    // Reciprocal and reciprocal square root seeds (PGR 11-41, 11-43).
                    cout << "static inline float " << name(&f) << "(float x){float y;asm(\"%F0 = "
                         << (f.getName() == "frecipsf" ? "RECIPS" : "RSQRTS")
                         << " %F1;\" : \"=r\"(y) : \"r\"(x));return y;}\n";
                    continue;
                }
                signature(f, name(&f));
                cout << ";\n";
                if (f.getName() == "__cxa_pure_virtual" && f.isDeclaration())
                    cout << "void __cxa_pure_virtual(void){for(;;){}}\n";
            }
        for (bool define : {false, true})
            for (auto &g : m.globals()) {
                if (g.getSection() == "llvm.metadata" && g.hasLocalLinkage() && g.hasZeroLiveUses())
                    continue;
                if (g.isDeclaration() && define)
                    continue;
                if (g.getName().starts_with("llvm.") || g.isThreadLocal())
                    unsupported(&g);
                if (g.hasLocalLinkage())
                    cout << "static ";
                else if (!define)
                    cout << "extern ";
                section(g);
                if (auto align = g.getAlign(); align && align->value() > 4)
                    cout << "__attribute__((aligned(" << align->value() / 4 << "))) ";
                cout << "unsigned " << name(&g) << "["
                     << (dl.getTypeAllocSize(g.getValueType()) + 3) / 4 << "]";
                if (define && !g.getInitializer()->isNullValue()) {
                    cout << "={";
                    init(g.getInitializer());
                    cout << "}";
                }
                cout << ";\n";
            }
        for (auto &f : m)
            if (!f.isDeclaration())
                function(f);
        for (auto &a : m.aliases()) {
            auto *f = dyn_cast<Function>(a.getAliaseeObject());
            if (!f)
                unsupported(&a);
            signature(*f, name(&a));
            cout << "{" << (f->getReturnType()->isVoidTy() ? "" : "return ") << name(f) << "(";
            for (auto &arg : f->args())
                cout << (arg.getArgNo() ? "," : "") << name(&arg);
            cout << ");}\n";
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    LLVMContext ctx;
    SMDiagnostic err;
    auto m = parseIRFile(argv[1], err, ctx);
    if (!m) {
        err.print(argv[0], errs());
        return 1;
    }
    LoopAnalysisManager loops;
    FunctionAnalysisManager functions;
    CGSCCAnalysisManager scc;
    ModuleAnalysisManager modules;
    PassBuilder builder;
    builder.registerLoopAnalyses(loops);
    builder.registerFunctionAnalyses(functions);
    builder.registerCGSCCAnalyses(scc);
    builder.registerModuleAnalyses(modules);
    builder.crossRegisterProxies(loops, functions, scc, modules);
    // The opaque word-address marker makes even a fixed pointer look dynamic
    // to Clang. Expose only direct global initializers, never indexed accesses.
    if (auto *ctors = m->getNamedGlobal("llvm.global_ctors")) {
        for (auto &entry : ctors->getInitializer()->operands()) {
            auto *fn = dyn_cast<Function>(cast<ConstantStruct>(entry.get())->getOperand(1));
            if (!fn)
                unsupported(ctors);
            for (auto &i : make_early_inc_range(instructions(fn))) {
                auto *call = dyn_cast<CallInst>(&i);
                if (!call || !call->getCalledFunction() || call->getCalledFunction()->getName() != "__sharc_word_pointer" ||
                    !isa<ConstantInt>(call->getArgOperand(0)) || !call->hasOneUse())
                    continue;
                auto *ptr = dyn_cast<IntToPtrInst>(*call->user_begin());
                auto *store = ptr && ptr->hasOneUse() ? dyn_cast<StoreInst>(*ptr->user_begin()) : nullptr;
                if (store && isa<GlobalVariable>(store->getPointerOperand())) {
                    call->replaceAllUsesWith(call->getArgOperand(0));
                    call->eraseFromParent();
                }
            }
        }
        ModulePassManager pm;
        pm.addPass(GlobalOptPass());
        pm.run(*m, modules);
        if (auto *remaining = m->getNamedGlobal("llvm.global_ctors"); remaining && remaining->getInitializer()->isNullValue())
            remaining->eraseFromParent();
    }
    Lower{m->getDataLayout(), functions, DenseMap<Value *, string>()}.emit(*m);
}
