// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Lower scalar Clang IR to sharc-cc's freestanding C subset. Addresses in the
// emitted program are always native word addresses, including vtable slots.
#include <algorithm>
#include <iomanip>
#include <iostream>
#include <llvm/ADT/MapVector.h>
#include <llvm/Analysis/AliasAnalysis.h>
#include <llvm/Analysis/AssumptionCache.h>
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
#include <llvm/Transforms/Scalar/SROA.h>
#include <llvm/Transforms/Utils/UnrollLoop.h>
#include <sstream>

using namespace llvm;
using std::string, std::to_string, std::cout;

namespace {
// TRLC-LINKS: REQ-TC-1641
[[noreturn]] void unsupported(const Value *v) {
    errs() << "sharc-cxx: unsupported IR: " << *v << '\n';
    exit(1);
}

// TRLC-LINKS: REQ-TC-1641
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
    SmallPtrSet<Value *, 8> ringHeads;

    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
    string gep(GEPOperator *g) {
        SmallMapVector<Value *, APInt, 4> indexes;
        APInt offset(32, 0);
        if (!g->collectOffset(dl, 32, indexes, offset) || offset.getSExtValue() % 4)
            unsupported(g);
        if (ringHeads.contains(g))
            offset += 8;
        if (indexes.empty() && isa<GlobalVariable>(g->getPointerOperand()))
            return "((unsigned)&" + name(g->getPointerOperand()) + "[" +
                   to_string(offset.getSExtValue() / 4) + "])";
        string s = "(" + val(g->getPointerOperand());
        if (!offset.isZero())
            s += "+(" + to_string(offset.getSExtValue() / 4) + ")";
        for (auto &[index, scale] : indexes) {
            using namespace PatternMatch;
            Value *base;
            uint64_t shift, bytes;
            auto n = scale.getSExtValue();
            if (n % 4 == 0)
                s += "+" + val(index) + "*" + to_string(n / 4) + "u";
            // Folding the arithmetic shift is valid only if the byte offset
            // did not wrap across the sign bit before conversion to words.
            else if (n == 1 && index->getType()->isIntegerTy(32) &&
                     match(index, m_NSWShl(m_Value(base), m_ConstantInt(shift))) && shift >= 2 && shift < 32)
                s += "+(" + val(base) + "<<" + to_string(shift - 2) + "u)";
            else if (n == 1 && index->getType()->isIntegerTy(32) &&
                     match(index, m_NSWMul(m_Value(base), m_ConstantInt(bytes))) && bytes % 4 == 0 && bytes < (1u << 31))
                s += "+" + val(base) + "*" + to_string(bytes / 4) + "u";
            else if (scale.countr_zero() + computeKnownBits(index, dl).countMinTrailingZeros() >= 2)
                s += "+((int)(" + val(index) + "*" + to_string(n) + ")>>2)";
            else
                unsupported(g);
        }
        return s + ")";
    }

    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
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
                !offset.isZero() && offset.getSExtValue() % 4 == 0) {
                auto *base = g->getPointerOperand();
                auto words = offset.getSExtValue() / 4;
                // After channel unrolling, fold array[field][channel] back
                // into one short displacement from the object pointer.
                if (valueType->isPointerTy()) {
                    APInt total(32, 0);
                    auto *root = g->stripAndAccumulateConstantOffsets(dl, total, true);
                    if (isa<Argument>(root) && total.isIntN(7) && total.getZExtValue() % 4 == 0) {
                        base = root;
                        words = total.getZExtValue() / 4;
                    }
                }
                // A distant inline array already indexed elsewhere can serve
                // as a short-offset base for its unrolled reads and writes.
                if (words > 31 && valueType->isFloatTy() && isa<Argument>(base)) {
                    for (auto &prior : *i.getParent()) {
                        auto *l = dyn_cast<LoadInst>(&prior);
                        auto *p = l ? dyn_cast<GetElementPtrInst>(l->getPointerOperand()) : nullptr;
                        APInt start(32, 0);
                        if (p && p->getPointerOperand() == base && p->accumulateConstantOffset(dl, start) &&
                            start.getSExtValue() % 4 == 0 && llvm::any_of(p->users(), [](User *u) {
                                auto *index = dyn_cast<GetElementPtrInst>(u);
                                return index && !index->hasAllConstantIndices();
                            })) {
                            auto delta = words - start.getSExtValue() / 4;
                            if (delta >= 0 && delta <= 31 && llvm::any_of(p->users(), [&](User *u) {
                                    auto *s = dyn_cast<StoreInst>(u);
                                    return s && s->getPointerOperand() == p && s->getParent() == i.getParent();
                                })) {
                                base = p;
                                words = delta;
                                break;
                            }
                        }
                        if (&prior == &i)
                            break;
                    }
                }
                return cast + val(base) + ")[" + to_string(words) + "]" + suffix;
            }
            // Keep streams together when they resume after an inner loop. If
            // another block also indexes them, splitting the addressing modes
            // can leave both the integer address and the DAG cursor live.
            if (g && valueType->isFloatTy() && g->getNumIndices() == 1 &&
                dl.getTypeAllocSize(g->getSourceElementType()) == 4 && isa<LoadInst>(g->getPointerOperand()) &&
                isa<PHINode>(g->getOperand(1))) {
                auto *index = llvm::cast<PHINode>(g->getOperand(1));
                auto *loop = analyses.getResult<LoopAnalysis>(*i.getFunction()).getLoopFor(i.getParent());
                if (loop && !loop->isInnermost() && loop->getLoopLatch() == i.getParent() &&
                    loop->isLoopInvariant(g->getPointerOperand()) && loop->getHeader() == index->getParent()) {
                    unsigned streams = 0;
                    for (auto *u : index->users()) {
                        auto *addr = dyn_cast<GetElementPtrInst>(u);
                        if (!addr) continue;
                        if (addr->getParent() != i.getParent()) {
                            streams = 0;
                            break;
                        }
                        ++streams;
                    }
                    if (streams >= 2)
                        return cast + val(g->getPointerOperand()) + ")[" + val(index) + "]" + suffix;
                }
            }
            return "*" + cast + (load ? a : b) + ")" + suffix;
        }
        case I::Select:
            // A branch needs only zero/nonzero. Keep a remaining count as
            // the selected value instead of normalizing it to a boolean.
            if (i.hasOneUse() && isa<CondBrInst>(*i.user_begin()) &&
                PatternMatch::match(i.getOperand(2), PatternMatch::m_Zero())) {
                auto *test = dyn_cast<ICmpInst>(i.getOperand(1));
                if (test && test->getPredicate() == ICmpInst::ICMP_NE &&
                    test->getOperand(0)->getType()->isIntegerTy(32) &&
                    PatternMatch::match(test->getOperand(1), PatternMatch::m_Zero()))
                    return a + "?" + val(test->getOperand(0)) + ":0u";
            }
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
            // Expose a positive power-of-two divisor to the shift lowering.
            // Negate the quotient, not the dividend (which can be INT_MIN).
            if (auto *d = dyn_cast<ConstantInt>(i.getOperand(1)); d && i.getOpcode() == I::SDiv &&
                i.getType()->isIntegerTy(32) && d->isNegative() && !d->isMinValue(true) &&
                (-d->getValue()).isPowerOf2())
                return "0u-((int)" + a + "/" + to_string(-d->getSExtValue()) + ")";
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
    // TRLC-LINKS: REQ-TC-1641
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

    // A shared digit-reversal helper may have a different transform size at
    // each call. Reverse the full word and retain just the requested bits.
    // TRLC-LINKS: REQ-TC-1641
    bool reverseDigits(CallInst &call) {
        using namespace PatternMatch;
        auto *f = call.getCalledFunction();
        if (!f || !f->hasLocalLinkage() || f->size() != 4 || f->arg_size() != 2 ||
            !call.getType()->isIntegerTy(32) || !f->getArg(0)->getType()->isIntegerTy(32))
            return false;
        auto *size = dyn_cast<ConstantInt>(call.getArgOperand(1));
        auto &entry = f->getEntryBlock();
        auto *head = entry.getSingleSuccessor();
        if (!size || !size->getType()->isIntegerTy(32) || size->getSExtValue() <= 1 ||
            !size->getValue().isPowerOf2() || entry.size() != 1 || !head || head->size() != 5 ||
            llvm::range_size(head->phis()) != 3)
            return false;
        auto *branch = dyn_cast<CondBrInst>(head->getTerminator());
        if (!branch)
            return false;
        auto *body = branch->getSuccessor(0), *exit = branch->getSuccessor(1);
        auto *ret = dyn_cast<ReturnInst>(exit->getTerminator());
        if (body->size() != 6 || body->getSingleSuccessor() != head || exit->size() != 1 || !ret)
            return false;
        auto *x = cast<PHINode>(&head->front()), *y = cast<PHINode>(x->getNextNode());
        auto *bit = cast<PHINode>(y->getNextNode());
        CmpPredicate pred;
        if (ret->getReturnValue() != y || x->getIncomingValueForBlock(&entry) != f->getArg(0) ||
            !match(y->getIncomingValueForBlock(&entry), m_Zero()) || !match(bit->getIncomingValueForBlock(&entry), m_One()) ||
            !match(branch->getCondition(), m_ICmp(pred, m_Specific(bit), m_Specific(f->getArg(1)))) || pred != ICmpInst::ICMP_SLT ||
            !match(x->getIncomingValueForBlock(body), m_AShr(m_Specific(x), m_One())) ||
            !match(bit->getIncomingValueForBlock(body), m_Shl(m_Specific(bit), m_One())) ||
            !match(y->getIncomingValueForBlock(body), m_Or(m_Shl(m_Specific(y), m_One()), m_And(m_Specific(x), m_One()))))
            return false;
        cout << "asm volatile(\"I4 = %1; BITREV(I4,0); %0 = I4; %0 = LSHIFT %0 BY -" << 32-size->getValue().logBase2()
             << ";\" : \"=r\"(" << name(&call) << ") : \"r\"(" << val(call.getArgOperand(0)) << ") : \"I4\");\n";
        return true;
    }

    // while (index & bit) { index ^= bit; bit >>= 1; } index |= bit;
    // In reversed order this is an ordinary wrapping addition. Bits above
    // the starting mask survive even when every lower bit was set (PGR 6-25).
    // TRLC-LINKS: REQ-TC-1641
    bool matchReversedCarry(CondBrInst &branch, Value *&start, ConstantInt *&mask, PHINode *&a, PHINode *&b) {
        using namespace PatternMatch;
        auto *from = branch.getParent(), *exit = branch.getSuccessor(0), *body = branch.getSuccessor(1);
        auto *back = dyn_cast<CondBrInst>(body->getTerminator());
        if (!back || body == from || body == exit || body->size() != 7 ||
            back->getSuccessor(0) != exit || back->getSuccessor(1) != body ||
            llvm::range_size(body->phis()) != 2 || llvm::range_size(exit->phis()) != 2)
            return false;
        CmpPredicate entry, repeat;
        if (!match(branch.getCondition(), m_ICmp(entry, m_And(m_Value(start), m_ConstantInt(mask)), m_Zero())) ||
            entry != ICmpInst::ICMP_EQ || !mask->getType()->isIntegerTy(32) || !mask->getValue().isPowerOf2())
            return false;
        auto *bit = cast<PHINode>(&body->front()), *index = cast<PHINode>(bit->getNextNode());
        if (bit->getNumIncomingValues() != 2)
            return false;
        if (bit->getIncomingValueForBlock(from) != mask)
            std::swap(bit, index);
        auto *shift = bit->getIncomingValueForBlock(body);
        auto *clear = index->getIncomingValueForBlock(body);
        if (bit->getIncomingValueForBlock(from) != mask || index->getIncomingValueForBlock(from) != start ||
            !match(shift, m_LShr(m_Specific(bit), m_One())) || !match(clear, m_c_Xor(m_Specific(bit), m_Specific(index))) ||
            !match(back->getCondition(), m_ICmp(repeat, m_c_And(m_Specific(shift), m_Specific(clear)), m_Zero())) ||
            repeat != ICmpInst::ICMP_EQ || !bit->hasNUses(2) || !index->hasOneUse() ||
            !shift->hasNUses(3) || !clear->hasNUses(3) || !back->getCondition()->hasOneUse() ||
            !cast<Instruction>(back->getCondition())->getOperand(0)->hasOneUse())
            return false;
        a = cast<PHINode>(&exit->front());
        b = cast<PHINode>(a->getNextNode());
        if (a->getIncomingValueForBlock(body) != clear)
            std::swap(a, b);
        if (a->getNumIncomingValues() != 2 || !a->hasOneUse() || !b->hasOneUse() ||
            a->getIncomingValueForBlock(from) != start || a->getIncomingValueForBlock(body) != clear ||
            b->getIncomingValueForBlock(from) != mask || b->getIncomingValueForBlock(body) != shift ||
            !match(*a->user_begin(), m_c_Or(m_Specific(a), m_Specific(b))))
            return false;
        return true;
    }

    // TRLC-LINKS: REQ-TC-1641
    bool reversedCarry(CondBrInst &branch) {
        Value *start;
        ConstantInt *mask;
        PHINode *a, *b;
        if (!matchReversedCarry(branch, start, mask, a, b))
            return false;
        auto *exit = branch.getSuccessor(0);
        cout << "asm volatile(\"I4 = %1; BITREV(I4,0); BITREV(I4," << mask->getValue().reverseBits().getZExtValue()
             << "); %0 = I4;\" : \"=r\"(" << name(a) << ") : \"r\"(" << val(start) << ") : \"I4\");\n"
             << name(b) << "=0u;\ngoto " << name(exit) << ";\n";
        return true;
    }

    // A bounded scan tests index < end && remaining != 0, then tests the
    // bound again on exit. Keep the count unnormalized and recompute the
    // exit comparison rather than carrying a boolean through the loop.
    // TRLC-LINKS: REQ-TC-1641
    Value *boundedCount(SelectInst *s) {
        using namespace PatternMatch;
        if (!s || !s->hasOneUse() || !isa<CondBrInst>(*s->user_begin()))
            return nullptr;
        auto *bound = dyn_cast<ICmpInst>(s->getCondition());
        auto *exit = cast<CondBrInst>(*s->user_begin())->getSuccessor(1);
        auto *done = dyn_cast<CondBrInst>(exit->getTerminator());
        Value *count;
        CmpPredicate pred;
        if (!bound || bound->getPredicate() != ICmpInst::ICMP_SLT ||
            !bound->getOperand(0)->getType()->isIntegerTy(32) || !bound->hasNUses(2) ||
            !done || done->getCondition() != bound || exit->getSinglePredecessor() != s->getParent() ||
            !match(s->getFalseValue(), m_Zero()) || !match(s->getTrueValue(), m_ICmp(pred, m_Value(count), m_Zero())) ||
            pred != ICmpInst::ICMP_NE || !count->getType()->isIntegerTy(32))
            return nullptr;
        return count;
    }

    // LLVM can give a two-trip loop both a first-iteration flag and a 0/1
    // index. Test the index directly so the flag needn't survive calls.
    // TRLC-LINKS: REQ-TC-1641
    string branchCondition(Value *condition) {
        if (auto *cmp = dyn_cast<ICmpInst>(condition); cmp && cmp->hasNUses(2))
            for (auto *user : cmp->users())
                if (boundedCount(dyn_cast<SelectInst>(user)))
                    return compare(*cmp);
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
    // TRLC-LINKS: REQ-TC-1641
    void edge(BasicBlock &from, BasicBlock *to) {
        cout << "{\n";
        for (auto &p : to->phis())
            cout << type(p.getType()) << " t" << name(&p) << "="
                 << val(p.getIncomingValueForBlock(&from)) << ";\n";
        for (auto &p : to->phis())
            cout << name(&p) << "=t" << name(&p) << ";\n";
        cout << "goto " << name(to) << ";}\n";
    }

    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
    bool atWord(Value *p, Value *base, unsigned index) {
        APInt off(32, 0), start(32, 0);
        return p->stripAndAccumulateConstantOffsets(dl, off, true) ==
                   base->stripAndAccumulateConstantOffsets(dl, start, true) && off - start == index * 4;
    }

    // Keep the six descriptor accesses off the instruction fetch bus.
    // Load DAG2 through DAG1, leaving two loads before M12 is used.
    static constexpr auto exchangeBody =
        ", DO (PC,14) UNTIL LCE; I12 = DM(-2,I4); M12 = DM(0,I4); R0 = DM(0,I4); R1 = DM(0,I5); PM(M12,I12) = R1;"
        "R3 = DM(1,I4); R3 = R0 - R3, R4 = DM(-1,I4); IF LT R3 = R3 + R4; "
        "R0 = R0 + 1, M12 = R3; COMP(R0,R4); IF EQ R0 = R0 XOR R0; R1 = PM(M12,I12);"
        "DM(I5,1) = R1; DM(I4,4) = R0;";

    // Eight-lane in-place Walsh transform followed by independent gains.
    // Keep the three butterfly stages and each multiply's operand order.
    // TRLC-LINKS: REQ-TC-1641
    Instruction *walsh8(LoadInst *first, Loop *banks = nullptr, Value *heads = nullptr, unsigned passes = 0) {
        auto *buf = first->getPointerOperand();
        Instruction *p = first, *lane[8];
        auto load = [&]() {
            auto *l = dyn_cast<LoadInst>(p);
            return l && l->isSimple() && l->getType()->isFloatTy() ? l : nullptr;
        };
        for (unsigned i = 0; i < 8; ++i) {
            auto *x = load();
            if (!x || !x->hasNUses(2) || !atWord(x->getPointerOperand(), buf, i))
                return nullptr;
            lane[i] = x;
            p = x->getNextNode();
        }
        for (unsigned step : {1, 2, 4}) {
            for (unsigned i = 0; i < 8; ++i) {
                if (i & step)
                    continue;
                auto *sum = p;
                if (sum->getOpcode() != Instruction::FAdd || sum->getOperand(0) != lane[i] ||
                    sum->getOperand(1) != lane[i+step] || !sum->hasNUses(step == 4 ? 1 : 2))
                    return nullptr;
                auto *diff = sum->getNextNode();
                if (diff->getOpcode() != Instruction::FSub || diff->getOperand(0) != lane[i] ||
                    diff->getOperand(1) != lane[i+step] || !diff->hasNUses(step == 4 ? 1 : 2))
                    return nullptr;
                lane[i] = sum;
                lane[i+step] = diff;
                p = diff->getNextNode();
            }
        }
        auto *gain = load();
        if (!gain)
            return nullptr;
        auto &aa = analyses.getResult<AAManager>(*first->getFunction());
        bool gainFirst[8];
        SmallVector<StoreInst *, 8> stores;
        for (unsigned i = 0; i < 8; ++i) {
            if (i && isa<GetElementPtrInst>(p) && p->hasOneUse() && *p->user_begin() == p->getNextNode())
                p = p->getNextNode();
            auto *g = load();
            if (!g || !g->hasOneUse() || !atWord(g->getPointerOperand(), gain->getPointerOperand(), i))
                return nullptr;
            // Read ahead only across stores that cannot supply this gain.
            for (auto *s : stores)
                if (!aa.isNoAlias(MemoryLocation::get(g), MemoryLocation::get(s)))
                    return nullptr;
            auto *mul = g->getNextNode();
            if (mul->getOpcode() != Instruction::FMul || !mul->hasOneUse())
                return nullptr;
            gainFirst[i] = mul->getOperand(0) == g;
            auto *store = dyn_cast<StoreInst>(mul->getNextNode());
            if (mul->getOperand(gainFirst[i] ? 0 : 1) != g || mul->getOperand(gainFirst[i] ? 1 : 0) != lane[i] ||
                !store || !store->isSimple() || store->getValueOperand() != mul ||
                !atWord(store->getPointerOperand(), buf, i))
                return nullptr;
            stores.push_back(store);
            p = store->getNextNode();
        }
        Value *weights = gain->getPointerOperand();
        if (banks) {
            auto *g = dyn_cast<GetElementPtrInst>(weights);
            if (!g || g->getNumIndices() != 1 || g->getOperand(1) != banks->getCanonicalInductionVariable() ||
                dl.getTypeAllocSize(g->getSourceElementType()) != 32 || !banks->isLoopInvariant(g->getPointerOperand()))
                return nullptr;
            weights = g->getPointerOperand();
            for (; !p->isTerminator(); p = p->getNextNode())
                if (p->mayReadOrWriteMemory() || p->mayHaveSideEffects())
                    return nullptr;
        }
        // Finish each half before joining them. A dual add/subtract (PGR
        // 12-13) can refresh the ring cursor or fetch the next gain.
        constexpr unsigned x[] = {0,1,3,4,9,10,11,13}, w[] = {5,6,14,15,7};
        cout << "asm volatile(\"I0 = %0; I3 = %1;";
        if (banks)
            cout << "I4 = %2; I5 = %0; LCNTR = " << passes << ", DO (PC,41) UNTIL LCE; LCNTR = 8" << exchangeBody;
        cout << "R0 = DM(0,I0); R1 = DM(1,I0);";
        auto pair = [&](unsigned a, unsigned b) {
            cout << "F" << x[a] << " = F" << x[a] << " + F" << x[b]
                 << ", F" << x[b] << " = F" << x[a] << " - F" << x[b];
        };
        pair(0,1); cout << ", R3 = DM(2,I0); R4 = DM(3,I0);";
        pair(2,3); cout << ", R9 = DM(4,I0);";
        pair(0,2); cout << ", R10 = DM(5,I0);";
        pair(1,3); cout << ", R11 = DM(6,I0);";
        pair(4,5); cout << ", R13 = DM(7,I0);";
        pair(6,7); cout << (banks ? ", I5 = I0;" : ";");
        pair(4,6); cout << ";";
        pair(5,7); cout << ", R5 = DM(I3,1);";
        for (unsigned i = 0; i < 4; ++i) {
            pair(i,i+4);
            cout << ", R" << w[i+1] << " = DM(I3,1);";
        }
        for (unsigned i = 0; i < 8; ++i) {
            auto a = x[i], b = w[i%5];
            cout << "F" << a << " = F" << (gainFirst[i] ? b : a) << " * F" << (gainFirst[i] ? a : b);
            if (i < 3)
                cout << ", R" << b << " = DM(I3,1);";
            else
                cout << ", DM(" << i-3 << ",I0) = R" << x[i-3] << ";";
        }
        for (unsigned i = 5; i < 8; ++i)
            cout << "DM(" << i << ",I0) = R" << x[i] << ";";
        cout << "\" : : \"r\"(" << val(buf) << "),\"r\"(" << val(weights) << ")";
        if (banks)
            cout << ",\"r\"(" << val(heads) << ") : \"I4\",\"I5\",\"I12\",\"M12\",";
        else
            cout << " : ";
        cout << "\"I0\",\"I3\",";
        for (auto r : x) cout << "\"R" << r << "\",";
        for (auto r : w) cout << "\"R" << r << "\",";
        cout << "\"memory\");\n";
        return stores.back();
    }

    // Clang hoists the common input of a matrix-vector product out of the row
    // loop. Reload a readonly, restricted input instead of spilling the row.
    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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

    // Sum a word from each non-null object in a pointer array. PASS leaves
    // zero for a missing object and predicates the field read itself.
    // TRLC-LINKS: REQ-TC-1641
    bool nullableSum(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        auto *join = branch->getSuccessor(0), *take = branch->getSuccessor(1);
        if (loop->getHeader() != &bb || loop->getNumBlocks() != 3 || loop->getLoopLatch() != join ||
            !loop->contains(take) || take->getSinglePredecessor() != &bb || take->getSingleSuccessor() != join ||
            loop->getExitingBlock() != join)
            return false;
        auto *result = dyn_cast<PHINode>(&join->front());
        if (!result || !result->getType()->isIntegerTy(32))
            return false;
        auto *sum = dyn_cast<PHINode>(result->getIncomingValueForBlock(&bb));
        Value *field, *object;
        CmpPredicate pred;
        if (!sum || sum->getParent() != &bb || sum->getIncomingValueForBlock(join) != result ||
            !match(result->getIncomingValueForBlock(take), m_c_Add(m_Specific(sum), m_Value(field))) ||
            !match(branch->getCondition(), m_ICmp(pred, m_Value(object), m_Zero())) || pred != ICmpInst::ICMP_EQ)
            return false;
        auto *ptr = dyn_cast<LoadInst>(object), *word = dyn_cast<LoadInst>(field);
        if (!ptr || !ptr->getType()->isPointerTy() || ptr->getParent() != &bb || !ptr->isSimple() ||
            !word || word->getParent() != take || !word->isSimple())
            return false;
        auto &se = analyses.getResult<ScalarEvolutionAnalysis>(*bb.getParent());
        auto *slot = ptr->getPointerOperand();
        auto *gep = dyn_cast<GetElementPtrInst>(slot);
        auto *cursor = dyn_cast<PHINode>(slot);
        if (gep && gep->getNumIndices() == 1 && loop->isLoopInvariant(gep->getPointerOperand()))
            cursor = dyn_cast<PHINode>(gep->getOperand(1));
        APInt off(32, 0);
        if (!cursor || cursor->getParent() != &bb || wordStride(slot, loop, se) != 1 ||
            word->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, off, true) != ptr ||
            !off.isIntN(7) || off.getZExtValue() % 4)
            return false;
        for (auto *block : {&bb, take, join})
            for (auto &i : *block) {
                if (&i != ptr && &i != word && (i.mayHaveSideEffects() || i.mayReadFromMemory()))
                    return false;
                if (&i != result && llvm::any_of(i.users(), [&](User *u) {
                        return !loop->contains(cast<Instruction>(u));
                    }))
                    return false;
            }
        unsigned n = se.getSmallConstantTripCount(loop);
        if (n < 4 || n > 65535)
            return false;
        // Keep even a suppressed access away from address zero (IOP space).
        cout << "asm volatile(\"I12 = %1; I4 = %1; R0 = %2; LCNTR = " << n << ", DO (PC,5) UNTIL LCE; "
             << "R1 = PM(I12,1); R2 = PASS R1; IF NE I4 = R1; IF NE R2 = DM(" << off.getZExtValue() / 4
             << ",I4); R0 = R0 + R2; %0 = R0;\" : \"=r\"(" << name(result) << ") : \"r\"("
             << (gep ? expr(*gep) : val(slot)) << "),\"r\"(" << val(sum)
             << ") : \"I4\",\"I12\",\"R0\",\"R1\",\"R2\",\"memory\");\n";
        edge(*join, loop->getExitBlock());
        return true;
    }

    // Gather one delayed sample per descriptor, copying and summing in order.
    // A conditional DM read keeps the length field untouched on the fast arm.
    // TRLC-LINKS: REQ-TC-1641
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
        // Only prefetch indices when stores cannot change a later row.
        // Ring data can still alias the output: keep sample accesses ordered.
        auto &aa = analyses.getResult<AAManager>(*bb.getParent());
        bool pipeline = n >= 8 && aa.isNoAlias(row->getPointerOperand(), LocationSize::precise(4 * stride * n),
                                               dst->getPointerOperand(), LocationSize::precise(4 * n));
        cout << "asm volatile(\"I4 = %1; I5 = %2; R0 = %3; M4 = " << 1 - stride << "; ";
        const char *indices = "R1 = DM(2,I4); R2 = DM(3,I4); ";
        if (pipeline)
            cout << "R4 = " << n << "; " << indices;
        cout << "LCNTR = " << n << ", DO (PC,9) UNTIL LCE; ";
        if (!pipeline)
            cout << indices;
        cout << "R1 = R1 - R2, R3 = DM(I4," << stride
             << "); IF LT R2 = DM(M4,I4); IF LT R1 = R1 + R2; R1 = R1 + R3; ";
        // Fill both I0 latency slots. A parallel countdown suppresses the
        // final prefetch without testing LCE inside the short hardware loop.
        if (pipeline)
            cout << "R4 = R4 - 1, I0 = R1; IF GT R1 = DM(2,I4); IF GT R2 = DM(3,I4); "
                    "R3 = DM(0,I0); F0 = F0 + F3, DM(I5,1) = R3; ";
        else
            cout << "I0 = R1; R1 = DM(0,I0); F0 = F0 + F1, DM(I5,1) = R1; ";
        cout << "%0 = R0;\" : \"=r\"(" << name(add) << ") : \"r\"("
             << val(row->getPointerOperand()) << "),\"r\"(" << val(dst->getPointerOperand()) << "),\"r\"(" << val(sum)
             << ") : \"I0\",\"I4\",\"I5\",\"R0\",\"R1\",\"R2\",\"R3\","
             << (pipeline ? "\"R4\"," : "") << "\"M4\",\"memory\");\n";
        edge(*join, loop->getExitBlock());
        return true;
    }

    // Update a one-pole state and scatter a weighted sample to each ring.
    // The write may change the next input or coefficient, so keep every
    // memory operation in order, including the length read after the write.
    // TRLC-LINKS: REQ-TC-1641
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
        // Keep the six descriptor accesses on DM so only the ring write
        // competes with instruction fetch. The head is distinct from the
        // state, so read it early and transfer it to M12 before incrementing.
        // Reuse the gather's I0 so I2 can hold state across both kernels.
        cout << "asm volatile(\"I4 = %0; I5 = %1; I0 = %2; I3 = %3; R5 = %4; LCNTR = " << count
             << ", DO (PC,15) UNTIL LCE; R2 = DM(I5,1); F2 = F2 - F5, R0 = DM(2,I4); F2 = F2 - F0, R1 = DM(0,I0); "
             << "F2 = F1 * F2, R3 = DM(0,I4); F0 = F0 + F2, M12 = R3; DM(2,I4) = R0; I12 = DM(-2,I4); "
             << "R3 = R3 + 1, R1 = DM(1,I0); F0 = F0 * F1, R2 = DM(I3,1); F2 = F2 + F0; "
             << "PM(M12,I12) = R2; R4 = DM(-1,I4); COMP(R3,R4); IF EQ R3 = R3 XOR R3; DM(I4,5) = R3;\" : : \"r\"("
             << val(row->getPointerOperand()) << "+2u),\"r\"(" << val(x->getPointerOperand()) << "),\"r\"("
             << val(rate->getPointerOperand()) << "),\"r\"(" << val(y->getPointerOperand()) << "),\"r\"(" << val(bias)
             << ") : \"M12\",\"I12\",\"I0\",\"I3\",\"I4\",\"I5\",\"R0\",\"R1\",\"R2\",\"R3\",\"R4\",\"R5\",\"memory\");\n";
        edge(*loop->getHeader(), loop->getExitBlock());
        return true;
    }

    // Exchange one sample with each ring in an array of descriptors. Preserve
    // memory order: several descriptors may point at the very same storage.
    // TRLC-LINKS: REQ-TC-1641
    bool ringExchange(BasicBlock &bb, Loop *loop, ScalarEvolution &se, bool plan = false) {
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
            return !plan && ringScatter(ops, loop, count);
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
        // Bias a private descriptor array at its constant field offset, before
        // the outer loop indexes a bank. Shared bases must stay unbiased.
        auto *bank = dyn_cast<GetElementPtrInst>(row->getPointerOperand());
        auto *field = bank ? dyn_cast<GetElementPtrInst>(bank->getPointerOperand()) : nullptr;
        if (plan) {
            if (field && field->hasAllConstantIndices() && field->hasOneUse() && bank->hasOneUse() &&
                field->getParent() != bank->getParent())
                ringHeads.insert(field);
            return true;
        }
        // Fuse only complete banks. The nested DO advances the descriptors
        // and gains across banks, rewinding only the eight sample positions.
        auto *outer = loop->getParentLoop();
        if (count == 8 && field && ringHeads.contains(field) && outer && outer->getNumBlocks() == 3 &&
            outer->getExitBlock() && outer->getLoopLatch() &&
            outer->getHeader()->getSingleSuccessor() == &bb && outer->getLoopLatch() == loop->getExitBlock() &&
            outer->getExitingBlock() == outer->getLoopLatch() && bb.getParent()->hasFnAttribute(Attribute::Hot) &&
            bank->getNumIndices() == 1 && dl.getTypeAllocSize(bank->getSourceElementType()) == 128 &&
            bank->getOperand(1) == outer->getCanonicalInductionVariable() && outer->isLoopInvariant(field) &&
            row->getOperand(1) == loop->getCanonicalInductionVariable() && outer->isLoopInvariant(data->getPointerOperand())) {
            auto *latch = outer->getLoopLatch();
            auto n = se.getSmallConstantTripCount(outer);
            LoadInst *first = nullptr;
            bool safe = true;
            for (auto *block : {outer->getHeader(), latch}) {
                for (auto &i : *block) {
                    if (!first && block == latch)
                        first = dyn_cast<LoadInst>(&i);
                    if (!first && (i.mayReadOrWriteMemory() || i.mayHaveSideEffects()) && !isa<NoAliasScopeDeclInst>(i))
                        safe = false;
                    if (llvm::any_of(i.users(), [&](User *u) { return !outer->contains(cast<Instruction>(u)); }))
                        safe = false;
                }
            }
            if (safe && first && first->getPointerOperand() == data->getPointerOperand() && n && n <= 65535 &&
                walsh8(first, outer, field, n)) {
                edge(*latch, outer->getExitBlock());
                return true;
            }
        }
        cout << "asm volatile(\"I4 = %0; I5 = %1; LCNTR = " << count << exchangeBody << "\" : : \"r\"(" << expr(*row)
             << (ringHeads.contains(field) ? "" : "+2u") << "),\"r\"(" << expr(*data)
             << ") : \"M12\",\"I12\",\"I4\",\"I5\",\"R0\",\"R1\",\"R3\",\"R4\",\"memory\");\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Eight ordered dot products sharing a gain stream and a wrapped sample
    // index. Keep all sums live across taps, even for external (scalar) data.
    // TRLC-LINKS: REQ-TC-1641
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
            auto *offset = dyn_cast<SCEVConstant>(se.getMinusSCEV(
                se.getSCEV(sample->getPointerOperand()), se.getSCEV(wrap)));
            if (!offset || offset->getAPInt() != 4*k)
                return false;
            // PHI order need not follow the sample offsets.
            auto sum = std::find_if(sums.begin()+k, sums.end(), [&](PHINode *p) {
                return match(p->getIncomingValueForBlock(&bb),
                             m_FAdd(m_Specific(p), m_FMul(m_Specific(loads[1]), m_Specific(sample))));
            });
            if (sum == sums.end())
                return false;
            std::swap(sums[k], *sum);
            results.push_back(sums[k]->getIncomingValueForBlock(&bb));
        }
        for (auto &i : bb)
            if (!llvm::is_contained(results, &i) && llvm::any_of(i.users(), [&](User *u) {
                    return cast<Instruction>(u)->getParent() != &bb;
                }))
                return false;

        // Keep the sums live across a pair of rows only if the second row
        // consumes exactly the first row's results and advances both streams.
        auto *outer = loop->getParentLoop();
        auto *base = dyn_cast<LoadInst>(start->getPointerOperand());
        auto *row = base ? dyn_cast<GetElementPtrInst>(base->getPointerOperand()) : nullptr;
        auto *channel = row && row->getNumIndices() == 1 ? dyn_cast<PHINode>(row->getOperand(1)) : nullptr;
        auto paired = [&] {
            if (!outer || outer->getNumBlocks() != 3 || !outer->getExitBlock() || !outer->getLoopPreheader() ||
                outer->getHeader()->getSingleSuccessor() != &bb ||
                !outer->getLoopLatch() || outer->getLoopLatch() != loop->getExitBlock() ||
                outer->getExitingBlock() != outer->getLoopLatch() ||
                se.getSmallConstantTripCount(outer) != 2 || !outer->isLoopInvariant(pos) ||
                !outer->isLoopInvariant(length) || !channel || !base->isSimple() ||
                channel->getParent() != outer->getHeader() || !channel->getType()->isIntegerTy(32) ||
                !match(channel->getIncomingValueForBlock(outer->getLoopPreheader()), m_Zero()) ||
                !match(channel->getIncomingValueForBlock(outer->getLoopLatch()), m_One()) ||
                !outer->isLoopInvariant(row->getPointerOperand()) || dl.getTypeAllocSize(row->getSourceElementType()) != 16 ||
                base->getParent() != outer->getHeader())
                return false;
            for (auto *p : {delay, gain})
                if (wordStride(p->getIncomingValueForBlock(outer->getHeader()), outer, se) != int(count))
                    return false;
            for (unsigned k = 0; k < 8; ++k) {
                auto *seed = dyn_cast<PHINode>(sums[k]->getIncomingValueForBlock(outer->getHeader()));
                if (!seed || seed->getParent() != outer->getHeader() ||
                    !match(seed->getIncomingValueForBlock(outer->getLoopPreheader()), m_PosZeroFP()) ||
                    seed->getIncomingValueForBlock(outer->getLoopLatch()) != results[k])
                    return false;
            }
            for (auto *block : {outer->getHeader(), outer->getLoopLatch()})
                for (auto &i : *block)
                    if ((&i != base && (i.mayHaveSideEffects() || i.mayReadFromMemory())) ||
                        llvm::any_of(i.users(), [&](User *u) { return !outer->contains(cast<Instruction>(u)); }))
                        return false;
            return true;
        }();

        // Pass the live-ins in one frame: the kernel needs 15 data registers.
        // Only F8..F11 can be the left ALU input of a parallel multiply/add.
        cout << "{unsigned a[13];a[0]=" << val(delay) << ";a[1]=" << val(gain) << ";a[2]=" << val(pos)
             << ";a[3]=" << val(length) << ";a[4]=" << val(paired ? row->getPointerOperand() : start->getPointerOperand()) << ";\n";
        if (!paired)
            for (unsigned k = 0; k < 8; ++k)
                cout << "a[" << k+5 << "]=cpp_bits(" << val(sums[k]) << ");\n";
        cout << "asm volatile(\"I0 = %0; R14 = DM(I0,1); I1 = R14; R14 = DM(I0,1); I5 = R14;"
             << "R5 = DM(I0,1); R6 = DM(I0,1); R13 = DM(I0,1);";
        constexpr unsigned regs[] = {8,9,10,11,1,2,3,7};
        for (auto r : regs)
            cout << "R" << r << (paired ? " = 0;" : " = DM(I0,1);");
        if (paired)
            cout << "I0 = R13; LCNTR = 2, DO (PC,23) UNTIL LCE; R13 = DM(I0,4);";
        cout << "LCNTR = " << count << ", DO (PC,18) UNTIL LCE; R14 = DM(I1,1);"
             << "R14 = R5 - R14, R0 = DM(I5,1); IF LT R14 = R14 + R6; R14 = R14 + R13; I4 = R14;"
             << "R4 = DM(I4,1); F12 = F0 * F4, R4 = DM(I4,1);"
             << "F12 = F0 * F4, F8 = F8 + F12, R4 = DM(I4,1); F12 = F0 * F4, F9 = F9 + F12, R4 = DM(I4,1);"
             << "F12 = F0 * F4, F10 = F10 + F12, R4 = DM(I4,1); F12 = F0 * F4, F11 = F11 + F12, R4 = DM(I4,1);"
             << "F1 = F1 + F12; F12 = F0 * F4, R4 = DM(I4,1); F2 = F2 + F12; F12 = F0 * F4, R4 = DM(I4,1);"
             << "F3 = F3 + F12; F12 = F0 * F4; F7 = F7 + F12;";
        if (paired)
            cout << "NOP; NOP; NOP; I0 = %0; MODIFY(I0,13);";
        for (int k = 0; k < 8; ++k)
            cout << "DM(" << k-8 << ",I0) = R" << regs[k] << ";";
        cout << "\" : : \"r\"(a) : \"I0\",\"I1\",\"I4\",\"I5\",";
        for (unsigned r = 0; r < 15; ++r)
            cout << "\"R" << r << "\",";
        cout << "\"memory\");\n";
        for (unsigned k = 0; k < 8; ++k)
            cout << name(results[k]) << "=cpp_float(a[" << k+5 << "]);\n";
        cout << "}\n";
        if (paired)
            edge(*outer->getLoopLatch(), outer->getExitBlock());
        else
            edge(bb, loop->getExitBlock());
        return true;
    }

    // Interchange a row mix so each column's three sums stay in registers.
    // Visit rows in their original order, including the first add to each seed.
    // TRLC-LINKS: REQ-TC-1641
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
        // Carry the second product into the next row. Peel both ends so the
        // first sum uses its seed and the last row never prefetches past input.
        cout << "asm volatile(\"I4 = %0; I5 = %1; I1 = %1; I0 = %2; M4 = " << width << "; MODIFY(I1," << rows
             << "); LCNTR = " << width << ", DO (PC,21) UNTIL LCE; R8 = DM(0,I0); R9 = DM(" << width
             << ",I0); R10 = DM(" << 2*width << ",I0); R4 = DM(I4,M4); F10 = F4 + F10, R0 = DM(I5,1); "
             << "F12 = F0 * F4, R0 = DM(I1,1); F13 = F0 * F4, F8 = F8 + F12, R4 = DM(I4,M4); "
             << "LCNTR = " << rows - 2 << ", DO (PC,3) UNTIL LCE; F10 = F4 + F10, R0 = DM(I5,1); "
             << "F12 = F0 * F4, F9 = F9 + F13, R0 = DM(I1,M6); F13 = F0 * F4, F8 = F8 + F12, R4 = DM(I4,M4); "
             << "F10 = F4 + F10, R0 = DM(I5,1); F12 = F0 * F4, F9 = F9 + F13, R0 = DM(I1,M6); "
             << "F13 = F0 * F4, F8 = F8 + F12; F9 = F9 + F13; MODIFY(I4,-" << width*rows-1
             << "); MODIFY(I5,-" << rows << "); MODIFY(I1,-" << rows << "); DM(" << width
             << ",I0) = R9; DM(" << 2*width << ",I0) = R10; DM(I0,1) = R8;\" : : \"r\"("
             << val(input) << "),\"r\"(" << val(weights) << "),\"r\"(" << val(output[1])
             << ") : \"I4\",\"I5\",\"I0\",\"I1\",\"M4\",\"R0\",\"R4\",\"R8\",\"R9\",\"R10\",\"R12\",\"R13\",\"memory\");\n";
        edge(*outer->getLoopLatch(), outer->getExitBlock());
        return true;
    }

    // A local helper can receive overlapping input/output buffers but separate
    // coefficients. Check whole objects at every call, not just the first word.
    // TRLC-LINKS: REQ-TC-1641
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

    // In-place transposed direct form II, with two adjacent delay words.
    // TRLC-LINKS: REQ-TC-1641
    bool transposedSection(Loop *loop, ArrayRef<Instruction *> ops, ArrayRef<PHINode *> sums, unsigned count,
                           Loop *bank, ScalarEvolution &se) {
        auto *pre = loop->getLoopPreheader(), *bb = loop->getHeader(), *exit = loop->getExitBlock();
        if (!pre || exit->getSinglePredecessor() != bb || exit->size() != 3 || !exit->getSingleSuccessor())
            return false;
        auto *input = dyn_cast<LoadInst>(ops.front());
        auto *output = dyn_cast<StoreInst>(ops.back());
        auto *ptr = input ? dyn_cast<GetElementPtrInst>(input->getPointerOperand()) : nullptr;
        if (!ptr || ptr->getNumIndices() != 1 || ptr->getOperand(1) != loop->getCanonicalInductionVariable() ||
            !loop->isLoopInvariant(ptr->getPointerOperand()) || !output || ptr != output->getPointerOperand() ||
            output->getValueOperand() != ops[2] || !input->hasNUses(3) || !ops[2]->hasNUses(3))
            return false;
        for (auto &i : *pre)
            if (i.mayHaveSideEffects())
                return false;
        Value *coeff = nullptr, *delay = nullptr;
        unsigned tap[] = {1, 3, 7, 4, 8};
        for (unsigned i = 0; i < 5; ++i) {
            auto *mul = ops[tap[i]];
            auto *c = dyn_cast<LoadInst>(mul->getOperand(0));
            if (mul->getOpcode() != Instruction::FMul || mul->getOperand(1) != (i < 3 ? ops[0] : ops[2]) ||
                !mul->hasOneUse() || !c || !c->isSimple() || c->getParent() != pre)
                return false;
            if (!i) coeff = c->getPointerOperand();
            if (!atWord(c->getPointerOperand(), coeff, i))
                return false;
        }
        auto add = [&](unsigned k, Value *a, Value *b) {
            return ops[k]->getOpcode() == Instruction::FAdd && ops[k]->getOperand(0) == a && ops[k]->getOperand(1) == b;
        };
        // The output recurrence identifies the first delay, regardless of PHI order.
        unsigned lead = ops[2]->getOperand(0) == sums[1];
        PHINode *state[] = {sums[lead], sums[1-lead]};
        if (!add(2, state[0], ops[1]) || !add(5, ops[3], ops[4]) || !ops[5]->hasOneUse() ||
            !add(6, state[1], ops[5]) || !add(9, ops[7], ops[8]))
            return false;
        for (unsigned i = 0; i < 2; ++i) {
            auto *s = dyn_cast<LoadInst>(state[i]->getIncomingValueForBlock(pre));
            auto *store = dyn_cast<StoreInst>(i ? exit->front().getNextNode() : &exit->front());
            auto *next = ops[i ? 9 : 6];
            if (!s || !s->isSimple() || s->getParent() != pre || !store || !store->isSimple() ||
                store->getPointerOperand() != s->getPointerOperand() || store->getValueOperand() != next ||
                state[i]->getIncomingValueForBlock(bb) != next || !next->hasNUses(2))
                return false;
            if (!i) delay = s->getPointerOperand();
            if (!atWord(s->getPointerOperand(), delay, i))
                return false;
        }
        APInt offset(32, 0);
        auto *base = coeff->stripAndAccumulateConstantOffsets(dl, offset, true);
        if (!offset.isIntN(29) || offset.getZExtValue() % 4)
            return false;
        int first = offset.getZExtValue() / 4;
        unsigned records = 0;
        int stride = 0;
        string initial;
        if (bank) {
            auto *header = bank->getHeader(), *latch = bank->getLoopLatch();
            auto *guard = dyn_cast<CondBrInst>(header->getTerminator());
            auto *bit = guard ? dyn_cast<TruncInst>(guard->getCondition()) : nullptr;
            auto *flag = bit ? dyn_cast<LoadInst>(bit->getOperand(0)) : nullptr;
            auto *cursor = dyn_cast<PHINode>(base);
            auto *lane = dyn_cast<GetElementPtrInst>(delay);
            if (!flag || !flag->isSimple() || !flag->getType()->isIntegerTy(32) ||
                flag->getParent() != header || flag->getPointerOperand() != base ||
                !cursor || cursor->getParent() != header || !bank->getLoopPreheader() || !latch ||
                guard->getSuccessor(0) != pre || guard->getSuccessor(1) != latch || pre->getSinglePredecessor() != header ||
                exit->getSingleSuccessor() != latch || bank->getExitingBlock() != latch ||
                !bank->isLoopInvariant(ptr->getPointerOperand()) || !lane || lane->getNumIndices() != 1 ||
                !bank->isLoopInvariant(lane->getOperand(1)) || !lane->getOperand(1)->getType()->isIntegerTy(32) ||
                dl.getTypeAllocSize(lane->getSourceElementType()) != 8 ||
                !atWord(lane->getPointerOperand(), base, first+5))
                return false;
            records = se.getSmallConstantTripCount(bank);
            stride = wordStride(cursor, bank, se);
            if (!records || records > 65535 || stride < 1 || stride > 31)
                return false;
            for (auto *block : bank->blocks())
                for (auto &i : *block)
                    if ((block != bb && block != exit && &i != flag && i.mayHaveSideEffects()) ||
                        llvm::any_of(i.users(), [&](User *u) { return !bank->contains(cast<Instruction>(u)); }))
                        return false;
            base = cursor->getIncomingValueForBlock(bank->getLoopPreheader());
            initial = val(base) + "+" + to_string(first+5) + "u+2u*" + val(lane->getOperand(1));
        }
        // PGR 4-70, 9-22: the ALU consumes the previous product. Store y
        // before reading the next x, and drain without reading past the end.
        // PGR 4-55: both paths reach the outer loop end. Advance the
        // descriptor and reset the audio cursor in the branch delay slots.
        cout << "asm volatile(\"";
        if (bank) {
            // Stop reading at the first enabled record: its stores may
            // change subsequent flags. The full loop retests in order.
            cout << "I1 = %1; R0 = R0 XOR R0; LCNTR = " << records << ", DO (PC,2) UNTIL LCE;"
                 << "IF EQ R0 = DM(I1," << stride << "); R0 = PASS R0; IF EQ JUMP (PC,29) (DB); I1 = %1; I5 = %2;"
                 << "LCNTR = " << records << ", DO (PC,25) UNTIL LCE; R0 = DM(0,I1); BTST R0 BY 0;"
                 << "IF SZ JUMP (PC,22) (DB); I4 = %0; MODIFY(I1," << stride << ");";
        } else
            cout << "I4 = %0; I1 = %1; I5 = %2;";
        cout << "R4 = DM(0,I4);";
        for (int i = 0; i < 5; ++i)
            cout << "R" << (i < 3 ? i : i+2) << " = DM(" << first+i-stride << ",I1);";
        cout << "F12 = F0 * F4, R8 = DM(I5,M6); F10 = F1 * F4, F3 = F8 + F12, R9 = DM(I5,M7);"
             << "LCNTR = " << count-1 << ", DO (PC,5) UNTIL LCE;"
             << "F12 = F3 * F5, DM(I4,M6) = R3; F10 = F2 * F4, F12 = F10 + F12;"
             << "F12 = F3 * F6, F8 = F9 + F12, R4 = DM(I4,M5); F12 = F0 * F4, F9 = F10 + F12;"
             << "F10 = F1 * F4, F3 = F8 + F12; F12 = F3 * F5, DM(I4,M6) = R3;"
             << "F10 = F2 * F4, F12 = F10 + F12; F12 = F3 * F6, F8 = F9 + F12;"
             << "F9 = F10 + F12, DM(I5,1) = R8; DM(I5,-1) = R9;";
        if (bank)
            cout << "MODIFY(I5," << stride << "); NOP;";
        cout << "\" : : \"r\"(" << val(ptr->getPointerOperand())
             << "),\"r\"(" << val(base) << "),\"r\"(" << (bank ? initial : val(delay)) << ") : \"I4\",\"I1\",\"I5\",\"R0\",\"R1\",\"R2\",\"R3\","
             << "\"R4\",\"R5\",\"R6\",\"R8\",\"R9\",\"R10\",\"R12\",\"memory\");\n";
        if (bank) edge(*bank->getLoopLatch(), bank->getExitBlock());
        else edge(*exit, exit->getSingleSuccessor());
        return true;
    }

    // Expose contiguous streams to the backend without reassociating reductions
    // or moving a load past a potentially aliasing store.
    // TRLC-LINKS: REQ-TC-1641
    bool floatLoop(BasicBlock &bb, Loop *loop, ScalarEvolution &se, Loop *bank = nullptr) {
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
        if (!fixedLoad && !strided && sums.size() == 2 && loads == 1 && body.size() == 11 && count <= 65535 &&
            transposedSection(loop, body, sums, count, bank, se))
            return true;
        if (bank)
            return false;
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
                 << "%F0 = F0 + F2, R2 = DM(I4,1); F1 = F1 + F2; DM(0,I5) = R1;\" : \"=r\"("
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
            // Transpose a 2x2 tile with a lane exchange (PGR 6-26, 9-22).
            // SIMD needs internal RAM (PGR 4-103), and reads both rows
            // before writing either, so prove disjointness over the full spans.
            Value *planes = interleave ? src : dst, *packed = interleave ? dst : src;
            unsigned span = (loads - 1) * pitch + count, words = loads * count;
            auto &aa = analyses.getResult<AAManager>(*bb.getParent());
            if (words >= 64 && !(loads & 1) && !(count & 1) &&
                aa.isNoAlias(planes, LocationSize::precise(4 * span), packed, LocationSize::precise(4 * words))) {
                auto first = interleave ? pitch : loads;
                auto second = interleave ? int(pitch) : 2 - int(loads);
                auto out = interleave ? loads : pitch;
                auto next = interleave ? 2 - int(loads) : int(pitch);
                cout << "if((unsigned)(" << val(planes) << "-0x80000u)<=" << 0x80000 - span
                     << "u && (unsigned)(" << val(packed) << "-0x80000u)<=" << 0x80000 - words
                     << "u){asm volatile(\"I4 = %0; I5 = %1; BIT SET MODE1 0x200000; NOP; LCNTR = "
                     << count / 2 << ", DO (PC,8) UNTIL LCE; LCNTR = " << loads / 2
                     << ", DO (PC,5) UNTIL LCE; R0 = DM(I4," << first << "); R1 = DM(I4," << second
                     << "); R1 <-> S0; DM(I5," << out << ") = R0; DM(I5," << next << ") = R1; MODIFY("
                     << (interleave ? "I4" : "I5") << "," << 2 - int(loads * pitch) << "); MODIFY("
                     << (interleave ? "I5" : "I4") << "," << loads << "); BIT CLR MODE1 0x200000; NOP;\""
                     << " : : \"r\"(" << val(src) << "),\"r\"(" << val(dst)
                     << ") : \"I4\",\"I5\",\"R0\",\"R1\",\"memory\");}else ";
            }
            // Restore the planar pointer to the next frame with the last
            // post-modify. Preserve load/store order for overlapping buffers.
            auto *global = dyn_cast<GlobalVariable>(getUnderlyingObject(dst));
            bool pm = interleave && global && global->getSection() == ".pmdata";
            auto *cursor = pm ? "I13" : "I5";
            cout << "asm volatile(\"I4 = %0; " << cursor << " = %1; M4 = " << 1 - int((loads - 1) * pitch)
                 << "; LCNTR = " << count << ", DO (PC, " << 2 * loads << ") UNTIL LCE;";
            for (unsigned k = 0; k < loads; ++k) {
                auto step = k + 1 == loads ? "M4" : to_string(pitch);
                cout << "R0 = DM(I4," << (interleave ? step : "1") << (pm ? ");PM(I13," : ");DM(I5,")
                     << (interleave ? "1" : step) << ") = R0;";
            }
            cout << "\" : : \"r\"(" << val(src) << "),\"r\"(" << val(dst)
                 << ") : \"I4\",\"" << cursor << "\",\"R0\",\"M4\",\"memory\");\n";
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
        // The gain may alias either stream. Pair only the two reads, and
        // reload the gain after each store, including between channels.
        if (fixedLoad && sums.empty() && count <= 65535 && body.size() == 8) {
            auto *gain = dyn_cast<LoadInst>(body[0]);
            auto channel = [&](unsigned k) {
                auto *g = dyn_cast<LoadInst>(body[k]);
                auto *x = dyn_cast<LoadInst>(body[k+1]);
                auto *mul = body[k+2];
                auto *s = dyn_cast<StoreInst>(body[k+3]);
                return g && x && s && g->getPointerOperand() == gain->getPointerOperand() &&
                       !loop->isLoopInvariant(x->getPointerOperand()) && g->hasOneUse() && x->hasOneUse() &&
                       mul->getOpcode() == Instruction::FMul && mul->hasOneUse() &&
                       mul->getOperand(0) == g && mul->getOperand(1) == x && s->getValueOperand() == mul &&
                       s->getPointerOperand() == x->getPointerOperand();
            };
            if (gain && loop->isLoopInvariant(gain->getPointerOperand()) && channel(0) && channel(4)) {
                cout << "asm volatile(\"I4 = %0; I12 = %1; I13 = %2; LCNTR = " << count
                     << ", DO (PC,6) UNTIL LCE; R0 = DM(I4,M5), R4 = PM(I12,M13);"
                        "F0 = F0 * F4; PM(I12,M14) = R0; R0 = DM(I4,M5), R4 = PM(I13,M13);"
                        "F0 = F0 * F4; PM(I13,M14) = R0;\" : : \"r\"(" << val(gain->getPointerOperand())
                     << "),\"r\"(" << val(cast<LoadInst>(body[1])->getPointerOperand())
                     << "),\"r\"(" << val(cast<LoadInst>(body[5])->getPointerOperand())
                     << ") : \"I4\",\"I12\",\"I13\",\"R0\",\"R4\",\"memory\");\n";
                edge(bb, loop->getExitBlock());
                return true;
            }
        }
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
        // In a filter cascade, pair the independent input gain with the sum
        // feeding the next pole. Cross only arithmetic, never another access.
        if (sums.size() == 2 && loads == 3) {
            for (unsigned i = 4; i + 1 < body.size(); ++i) {
                auto *mul = body[i + 1];
                if (isa<LoadInst>(body[i]) && mul->getOpcode() == Instruction::FMul &&
                    mul->getOperand(1) == body[i] && loop->isLoopInvariant(mul->getOperand(0)) &&
                    body[i-4]->getOpcode() == Instruction::FAdd && body[i-3]->getOpcode() == Instruction::FSub &&
                    body[i-2]->getOpcode() == Instruction::FMul && body[i-1]->getOpcode() == Instruction::FAdd) {
                    std::rotate(body.begin() + i - 4, body.begin() + i, body.begin() + i + 2);
                    break;
                }
            }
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
    // TRLC-LINKS: REQ-TC-1641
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
        cout << "asm volatile(\"I4 = %0; I5 = %1; I0 = %2; R0 = %3; R1 = %4; R2 = %5; R3 = %6; ";
        // If neither cursor wraps before the final access, the distance from
        // the post-incremented writer to the reader stays constant. Keep the
        // write before the read even at zero delay or with aliased buffers.
        auto lastStart = limit->getSExtValue() + 2 - count->getSExtValue();
        if (lastStart >= 0)
            cout << "R4 = " << lastStart << "; R5 = MAX(R0,R1); COMP(R5,R4); IF GT JUMP (PC,12); "
                 << "R1 = R1 - R0; R0 = %2 + R0; R1 = R1 - 1, I0 = R0; M4 = R1; LCNTR = "
                 << count->getZExtValue() << ", DO (PC,5) UNTIL LCE; F2 = F3 + F2, R5 = DM(I4,M6); "
                    "DM(I0,1) = R5; R5 = DM(M4,I0); F5 = F2 * F5; DM(I5,M6) = R5; JUMP (PC,12); ";
        cout << "R4 = " << limit->getSExtValue() + 1 << "; LCNTR = " << count->getZExtValue() << ", DO (PC,9) UNTIL LCE;"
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

    // Pretested clears and bounded increments. An empty or reversed signed
    // interval must not touch memory.
    // TRLC-LINKS: REQ-TC-1641
    bool pretestedStores(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        auto *cmp = dyn_cast<ICmpInst>(branch->getCondition());
        if (loop->getHeader() != &bb || bb.size() != 3 || !cmp || !cmp->hasOneUse())
            return false;
        bool fixed = cmp->getPredicate() == ICmpInst::ICMP_EQ;
        auto *body = branch->getSuccessor(fixed ? 1 : 0);
        auto *idx = dyn_cast<PHINode>(cmp->getOperand(0));
        auto *end = cmp->getOperand(1);
        auto *latch = loop->getLoopLatch();
        if ((!fixed && cmp->getPredicate() != ICmpInst::ICMP_SLT) || !idx || idx != &bb.front() ||
            !idx->getType()->isIntegerTy(32) || !loop->isLoopInvariant(end) ||
            !latch || body->getSinglePredecessor() != &bb ||
            latch->getSingleSuccessor() != &bb || branch->getSuccessor(fixed ? 0 : 1) != loop->getExitBlock())
            return false;
        auto *inc = dyn_cast<BinaryOperator>(idx->getIncomingValueForBlock(latch));
        if (!inc || inc->getParent() != latch || !match(inc, m_Add(m_Specific(idx), m_One())))
            return false;
        auto *limit = dyn_cast<ConstantInt>(end);
        if (fixed && (idx != loop->getCanonicalInductionVariable() || !limit ||
                      limit->getZExtValue() < 4 || limit->getZExtValue() > 65535))
            return false;
        if (latch != body) {
            auto *test = dyn_cast<CondBrInst>(body->getTerminator());
            if (!fixed || body->size() != 4 || !test || test->getSuccessor(1) != latch ||
                latch->size() != 2 || !inc->hasOneUse())
                return false;
            auto *hit = test->getSuccessor(0);
            auto *p = dyn_cast<GetElementPtrInst>(&body->front());
            auto *load = p ? dyn_cast<LoadInst>(p->getNextNode()) : nullptr;
            ConstantInt *bound;
            CmpPredicate pred;
            if (!load || !load->isSimple() || !load->getType()->isIntegerTy(32) || !load->hasNUses(2) ||
                load->getPointerOperand() != p || !p->hasNUses(2) || p->getNumIndices() != 1 ||
                p->getOperand(1) != idx || dl.getTypeAllocSize(p->getSourceElementType()) != 4 ||
                !loop->isLoopInvariant(p->getPointerOperand()) || !test->getCondition()->hasOneUse() ||
                !match(test->getCondition(), m_ICmp(pred, m_Specific(load), m_ConstantInt(bound))) ||
                pred != ICmpInst::ICMP_SLT || hit->getSinglePredecessor() != body ||
                hit->getSingleSuccessor() != latch || hit->size() != 3)
                return false;
            auto *store = dyn_cast<StoreInst>(hit->front().getNextNode());
            if (!store || !store->isSimple() || store->getPointerOperand() != p ||
                store->getValueOperand() != &hit->front() || !hit->front().hasOneUse() ||
                !match(&hit->front(), m_Add(m_Specific(load), m_One())))
                return false;
            // Advance on every load. The predicated store addresses the
            // previous word without modifying I4, even on consecutive hits.
            cout << "asm volatile(\"I4 = %0; R1 = " << bound->getSExtValue() << "; LCNTR = " << limit->getZExtValue()
                 << ", DO (PC,4) UNTIL LCE; R0 = DM(I4,M6); R2 = R0 + 1; COMP(R0,R1); IF LT DM(M7,I4) = R2;\""
                 << " : : \"r\"(" << val(p->getPointerOperand()) << ") : \"I4\",\"R0\",\"R1\",\"R2\",\"memory\");\n"
                 << name(idx) << "=" << val(end) << ";\n";
            edge(bb, loop->getExitBlock());
            return true;
        }
        SmallVector<GetElementPtrInst *, 2> streams;
        APInt field(32, 0);
        uint64_t stride = 1;
        auto *i = &body->front();
        while (auto *p = dyn_cast<GetElementPtrInst>(i)) {
            if (p->getNumIndices() != 1 || p->getOperand(1) != idx || !p->hasOneUse() ||
                !loop->isLoopInvariant(p->getPointerOperand()))
                return false;
            auto *address = p;
            auto bytes = dl.getTypeAllocSize(p->getSourceElementType());
            if (bytes != 4) {
                // A single record stream can use the DAG modifier for the
                // record size and fold a constant field into the start.
                if (!fixed || !streams.empty() || !bytes || bytes % 4 || bytes > INT32_MAX)
                    return false;
                stride = bytes / 4;
                if (auto *g = dyn_cast<GetElementPtrInst>(p->getNextNode())) {
                    if (g->getPointerOperand() != p || !g->hasOneUse() || dl.getIndexTypeSizeInBits(g->getType()) != 32 ||
                        !g->accumulateConstantOffset(dl, field) || !field.isAligned(Align(4)))
                        return false;
                    address = g;
                }
            }
            auto *store = dyn_cast<StoreInst>(address->getNextNode());
            if (!store || !store->isSimple() || store->getPointerOperand() != address ||
                !match(store->getValueOperand(), m_Zero()) || dl.getTypeStoreSize(store->getValueOperand()->getType()) != 4)
                return false;
            streams.push_back(p);
            i = store->getNextNode();
        }
        if (streams.empty() || streams.size() > 2 || i != inc || (stride != 1 && streams.size() != 1))
            return false;
        auto *progress = dyn_cast<StoreInst>(inc->getNextNode());
        if (progress && (!progress->isSimple() || progress->getValueOperand() != inc ||
                         !loop->isLoopInvariant(progress->getPointerOperand())))
            return false;
        if (!inc->hasNUses(progress ? 2 : 1) || (progress ? progress->getNextNode() : inc->getNextNode()) != body->getTerminator())
            return false;
        if (!fixed)
            cout << "if ((int)" << val(idx) << " < (int)" << val(end) << ") {\n";
        bool pair = streams.size() == 2;
        cout << "asm volatile(\"I4 = %0; ";
        if (stride != 1)
            cout << "M4 = " << stride << "; ";
        if (pair)
            cout << "I12 = %1; ";
        if (progress)
            cout << "I5 = %" << streams.size() << "; R1 = %" << streams.size()+1 << "; ";
        cout << "R0 = R0 XOR R0; LCNTR = ";
        if (fixed)
            cout << limit->getZExtValue();
        else
            cout << "%" << streams.size() + (progress ? 2 : 0);
        cout << ", DO (PC," << streams.size() + bool(progress) << ") UNTIL LCE; ";
        // Keep both stores and the optional progress update ordered, even
        // when the two buffers overlap or the cursor aliases a buffer.
        if (progress)
            cout << "R1 = R1 + 1, ";
        cout << (stride == 1 ? "DM(I4,1) = R0; " : "DM(I4,M4) = R0; ");
        if (pair)
            cout << "PM(I12,1) = R0; ";
        if (progress)
            cout << "DM(0,I5) = R1; ";
        cout << "\" : : \"r\"(";
        if (stride != 1)
            cout << val(streams[0]->getPointerOperand()) << "+(" << field.getSExtValue()/4 << ")";
        else
            cout << expr(*streams[0]);
        cout << ")";
        if (pair)
            cout << ",\"r\"(" << expr(*streams[1]) << ")";
        if (progress)
            cout << ",\"r\"(" << val(progress->getPointerOperand()) << "),\"r\"(" << val(idx) << ")";
        if (!fixed)
            cout << ",\"r\"(" << val(end) << "-" << val(idx) << ")";
        cout << " : \"I4\",\"R0\"," << (stride != 1 ? "\"M4\"," : "") << (pair ? "\"I12\"," : "") << (progress ? "\"I5\",\"R1\"," : "")
             << "\"memory\");\n" << name(idx) << "=" << val(end) << ";\n";
        if (!fixed)
            cout << "}\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // TRLC-LINKS: REQ-TC-1641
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
        // A pre-tested word copy may overlap. Store each sample before
        // loading the next one, even when the destination trails by one.
        if (!post && bb.size() == 3 && body->size() == 6) {
            auto *n = dyn_cast<ConstantInt>(cmp->getOperand(1));
            auto *store = dyn_cast_or_null<StoreInst>(inc->getPrevNode());
            auto *load = store ? dyn_cast<LoadInst>(store->getValueOperand()) : nullptr;
            auto base = [&](Value *v) -> Value * {
                auto *g = dyn_cast<GetElementPtrInst>(v);
                if (!g || g->getNumIndices() != 1 || g->getOperand(1) != idx || !g->hasOneUse() ||
                    dl.getTypeAllocSize(g->getSourceElementType()) != 4 || !loop->isLoopInvariant(g->getPointerOperand()))
                    return nullptr;
                return g->getPointerOperand();
            };
            if (!n || n->getZExtValue() < 4 || n->getZExtValue() > 65535 || !load || load->getParent() != body ||
                !load->isSimple() || !load->hasOneUse() || !store->isSimple() || !inc->hasOneUse() ||
                !(load->getType()->isFloatTy() || load->getType()->isIntegerTy(32)))
                return false;
            auto *src = base(load->getPointerOperand()), *dst = base(store->getPointerOperand());
            if (!src || !dst)
                return false;
            cout << "asm volatile(\"I4 = %0; I5 = %1; LCNTR = " << n->getZExtValue()
                 << ", DO (PC,2) UNTIL LCE; R0 = DM(I4,M6); DM(I5,M6) = R0;\" : : \"r\"("
                 << val(src) << "),\"r\"(" << val(dst) << ") : \"I4\",\"I5\",\"R0\",\"memory\");\n";
            cout << name(idx) << "=" << val(n) << ";\n";
            edge(bb, loop->getExitBlock());
            return true;
        }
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
        bool paired = !abs && !count;
        if (pipeline) {
            // From +0, ABS results sort as signed words: NaN is all ones
            // (-1, PGR 11-8), so it loses just as in an ordered comparison.
            auto *pre = loop->getLoopPreheader();
            bool zero = pre && PatternMatch::match(peak->getIncomingValueForBlock(pre), PatternMatch::m_PosZeroFP());
            auto *update = zero ? "R0 = MAX(R0,R2);" : "COMP(F0,F2); IF LT R0 = R2;";
            // Load the next word alongside ABS, then drain without reading past the block.
            cout << "R1 = DM(I4,M6); LCNTR = " << count->getZExtValue() - 1
                 << ", DO (PC, " << (zero ? 2 : 3) << ") UNTIL LCE; F2 = ABS F1, R1 = DM(I4,M6);"
                 << update << " F2 = ABS F1; " << update;
        } else if (paired) {
            // Alternate the prefetched sample between R1 and R2. Each pair
            // consumes two words and leaves the next in R1, so use (n-1)/2
            // pairs and drain one word for odd lengths, two for even lengths.
            cout << "R2 = %3 - 1; R2 = LSHIFT R2 BY -1, R1 = DM(I4,M6);"
                    "IF SZ JUMP (PC,6); LCNTR = R2, DO (PC,4) UNTIL LCE;"
                    "COMP(F0,F1), R2 = DM(I4,M6); IF LT R0 = R1;"
                    "COMP(F0,F2), R1 = DM(I4,M6); IF LT R0 = R2;"
                    "COMP(F0,F1); IF LT R0 = R1; BTST %3 BY 0; IF NOT SZ JUMP (PC,4);"
                    "R1 = DM(I4,M6); COMP(F0,F1); IF LT R0 = R1;";
        } else {
            cout << "LCNTR = %3, DO (PC, " << (abs ? 4 : 3) << ") UNTIL LCE; R1 = DM(I4,M6);"
                 << (abs ? "F1 = ABS F1;" : "") << "COMP(F0,F1); IF LT R0 = R1;";
        }
        cout << " %0 = R0;\" : \"=r\"(" << name(post ? cast<Instruction>(pick) : peak)
             << ") : \"r\"(" << val(ptr->getPointerOperand()) << "),\"r\"(" << val(peak) << ")";
        if (!pipeline)
            cout << ",\"r\"(" << n << ")";
        cout << " : \"I4\",\"R0\",\"R1\"," << (pipeline || paired ? "\"R2\"," : "") << "\"memory\");}\n";
        if (!post)
            cout << name(idx) << "=" << n << ";\n";
        edge(bb, branch->getSuccessor(0));
        return true;
    }

    // Recover real-spectrum power from a packed complex FFT. Two masked
    // indices select conjugate bins; the twiddle table folds at a quarter turn.
    // TRLC-LINKS: REQ-TC-1641
    bool spectrumPower(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        auto *k = dyn_cast<PHINode>(&bb.front());
        Value *end;
        CmpPredicate test;
        if (!k || !k->getType()->isIntegerTy(32) || branch->getSuccessor(1) != &bb ||
            !match(branch->getCondition(), m_ICmp(test, m_Specific(k->getIncomingValueForBlock(&bb)), m_Value(end))) ||
            test != ICmpInst::ICMP_EQ || !loop->isLoopInvariant(end) ||
            !match(k->getIncomingValueForBlock(&bb), m_NSWAdd(m_Specific(k), m_One())))
            return false;
        SmallVector<LoadInst *, 6> x;
        StoreInst *store = nullptr;
        for (auto &i : bb) {
            if (llvm::any_of(i.users(), [&](User *u) { return cast<Instruction>(u)->getParent() != &bb; }))
                return false;
            if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && l->getType()->isFloatTy() && !store)
                x.push_back(l);
            else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple() && !store)
                store = s;
            else if (i.mayReadFromMemory() || i.mayHaveSideEffects())
                return false;
        }
        if (!store || x.size() != 6)
            return false;
        auto stream = [&](Value *p) -> GetElementPtrInst * {
            auto *g = dyn_cast<GetElementPtrInst>(p);
            return g && g->getNumIndices() == 1 && dl.getTypeAllocSize(g->getSourceElementType()) == 4 &&
                   loop->isLoopInvariant(g->getPointerOperand()) ? g : nullptr;
        };
        auto *a = stream(x[0]->getPointerOperand()), *b = stream(x[2]->getPointerOperand());
        auto *c = stream(x[4]->getPointerOperand()), *s = stream(x[5]->getPointerOperand());
        auto *out = stream(store->getPointerOperand());
        ConstantInt *mask;
        if (!a || !b || !c || !s || !out || a->getPointerOperand() != b->getPointerOperand() ||
            c->getPointerOperand() != s->getPointerOperand() || c->getOperand(1) != k || out->getOperand(1) != k ||
            !atWord(x[1]->getPointerOperand(), a, 1) || !atWord(x[3]->getPointerOperand(), b, 1) ||
            !match(a->getOperand(1), m_And(m_Shl(m_Specific(k), m_One()), m_ConstantInt(mask))) ||
            !match(b->getOperand(1), m_And(m_Mul(m_Specific(k), m_Specific(mask)), m_Specific(mask))))
            return false;
        // For mask = 2^p - 2, k*mask and -2*k have identical masked bits.
        uint64_t size = mask->getZExtValue() + 2;
        if (size < 4 || size > (1u << 30) || !isPowerOf2_64(size))
            return false;
        unsigned quarter = size / 4;
        if (!match(s->getOperand(1), m_Select(m_ICmp(test, m_Specific(k), m_SpecificInt(quarter-1)),
                m_NSWAdd(m_Specific(k), m_SpecificInt(0u-quarter)), m_NSWSub(m_SpecificInt(quarter), m_Specific(k)))) ||
            test != ICmpInst::ICMP_SGT)
            return false;
        // Match the ordered expression, including the sign of each half and
        // the two independent square operations. Never contract a multiply.
        Value *re, *im, *u, *v;
        auto real = m_FMul(m_FAdd(m_Specific(x[0]), m_Specific(x[2])), m_SpecificFP(0.5));
        auto imag = m_FMul(m_FSub(m_Specific(x[1]), m_Specific(x[3])), m_SpecificFP(0.5));
        if (!match(store->getValueOperand(), m_FAdd(m_FMul(m_Value(re), m_Deferred(re)),
                                                    m_FMul(m_Value(im), m_Deferred(im)))) ||
            !match(re, m_FAdd(real, m_FAdd(m_FMul(m_Specific(x[4]), m_Value(u)), m_FMul(m_Value(v), m_Specific(x[5]))))) ||
            !match(im, m_FAdd(imag, m_FSub(m_FMul(m_Specific(x[4]), m_Specific(v)), m_FMul(m_Specific(x[5]), m_Specific(u))))) ||
            !match(u, m_FMul(m_FAdd(m_Specific(x[1]), m_Specific(x[3])), m_SpecificFP(0.5))) ||
            !match(v, m_FMul(m_FSub(m_Specific(x[0]), m_Specific(x[2])), m_SpecificFP(-0.5))))
            return false;
        // Only three data registers remain for operands. A shared twiddle
        // table can arrive in an index register instead of a fourth data register.
        APInt bins(32, 0), table(32, 0), power(32, 0);
        auto *base = a->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, bins, true);
        bool separate = c->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, table, true) != base;
        if (out->getPointerOperand()->stripAndAccumulateConstantOffsets(dl, power, true) != base ||
            (bins | table | power).getZExtValue() % 4 || !loop->isLoopInvariant(base))
            return false;
        cout << "asm volatile(\"R0 = %1; R8 = " << bins.getSExtValue()/4 << "; R9 = %0 + R8; I4 = R9; I5 = R9; ";
        if (separate)
            cout << "R9 = %3; ";
        else
            cout << "R8 = " << table.getSExtValue()/4 << "; R9 = %0 + R8; ";
        cout << "MODIFY(I5,1); R8 = R9 + R0, I0 = R9; R9 = "
             << power.getSExtValue()/4 << "; R9 = %0 + R9, I1 = R8; R9 = R9 + R0; I3 = R9; R1 = "
             << mask->getZExtValue() << "; R2 = " << quarter << "; R4 = 0x3f000000; R5 = 0xbf000000; "
             << "LCNTR = %2, DO (PC,27) UNTIL LCE; R8 = R0 + R0; R9 = -R8; R8 = R8 AND R1; "
             << "R9 = R9 AND R1, M4 = R8; R8 = R0 - R2, M0 = R9; R8 = ABS R8; "
             << "R10 = DM(M4,I4); R11 = DM(M4,I5); R12 = DM(M0,I4); "
             << "F10 = F10 + F12, F12 = F10 - F12, R13 = DM(M0,I5); F11 = F11 + F13, F13 = F11 - F13; "
             << "F10 = F10 * F4, M4 = R8; F13 = F13 * F4, R8 = DM(I1,1); F11 = F11 * F4; "
             << "F12 = F12 * F5, R9 = DM(M4,I0); F14 = F8 * F11; F15 = F12 * F9; F8 = F8 * F12; F9 = F9 * F11; "
             << "F14 = F14 + F15; F8 = F8 - F9; F10 = F10 + F14; F13 = F13 + F8; "
             << "F10 = F10 * F10; F13 = F13 * F13; F10 = F10 + F13; R0 = R0 + 1, DM(I3,1) = R10;\" : : \"r\"("
             << val(base) << "),\"r\"(" << val(k) << "),\"r\"(" << val(end) << "-" << val(k) << ")";
        if (separate)
            cout << ",\"i\"(" << val(c->getPointerOperand()) << ")";
        cout << " : \"I0\",\"I1\",\"I3\",\"I4\",\"I5\",\"M0\",\"M4\",\"R0\",\"R1\",\"R2\",\"R4\",\"R5\","
             << "\"R8\",\"R9\",\"R10\",\"R11\",\"R12\",\"R13\",\"R14\",\"R15\",\"memory\");\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Radix-2 stage with interleaved complex pairs and a reflected cosine
    // table. The outer loop selects a twiddle; the inner visits its butterflies.
    // TRLC-LINKS: REQ-TC-1641
    bool butterflyStage(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        if (loop->getHeader() != &bb || loop->getNumBlocks() != 3 || loop->getSubLoops().size() != 1)
            return false;
        auto *entry = loop->getLoopPredecessor(), *tail = loop->getLoopLatch(), *exit = loop->getExitBlock();
        auto *body = branch->getSuccessor(0);
        auto *j = loop->getCanonicalInductionVariable();
        auto *g = dyn_cast<PHINode>(&body->front());
        auto *back = dyn_cast<CondBrInst>(body->getTerminator());
        auto *done = tail ? dyn_cast<CondBrInst>(tail->getTerminator()) : nullptr;
        // A preheader may materialize the table and data bases after the guard.
        auto *target = loop->getLoopPreheader();
        auto *check = target ? target->getSinglePredecessor() : entry;
        auto *guard = check ? dyn_cast<CondBrInst>(check->getTerminator()) : nullptr;
        if (!j || !j->getType()->isIntegerTy(32) || !guard || guard->getSuccessor(0) != (target ? target : &bb) ||
            !done || done->getSuccessor(0) != exit || done->getSuccessor(1) != &bb ||
            body != loop->getSubLoops()[0]->getHeader() || branch->getSuccessor(1) != tail ||
            !back || back->getSuccessor(0) != body || back->getSuccessor(1) != tail ||
            !g || g->getNumIncomingValues() != 2 || g->getIncomingValueForBlock(&bb) != j)
            return false;
        Value *half, *stride, *stage;
        uint64_t n;
        CmpPredicate pred;
        if (!match(done->getCondition(), m_ICmp(pred, m_Specific(j->getIncomingValueForBlock(tail)), m_Value(half))) ||
            pred != ICmpInst::ICMP_EQ || !loop->isLoopInvariant(half) ||
            !match(guard->getCondition(), m_ICmp(pred, m_Specific(half), m_Zero())) || pred != ICmpInst::ICMP_SGT ||
            !match(half, m_AShr(m_Value(stride), m_One())) || !match(stride, m_Shl(m_One(), m_Value(stage))) ||
            !match(branch->getCondition(), m_ICmp(pred, m_Specific(j), m_ConstantInt(n))) ||
            pred != ICmpInst::ICMP_ULT || n < 2 || n > 32768 || !isPowerOf2_64(n) ||
            !match(g->getIncomingValueForBlock(body), m_Add(m_Specific(g), m_Specific(stride))) ||
            !match(back->getCondition(), m_ICmp(pred, m_Specific(g->getIncomingValueForBlock(body)), m_SpecificInt(n))) ||
            pred != ICmpInst::ICMP_SLT)
            return false;

        SmallVector<LoadInst *> loads;
        SmallVector<StoreInst *> stores;
        for (auto *block : {&bb, body, tail}) {
            for (auto &i : *block) {
                if (llvm::any_of(i.users(), [&](User *u) { return !loop->contains(cast<Instruction>(u)); }))
                    return false;
                if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && l->getType()->isFloatTy())
                    loads.push_back(l);
                else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple() && block == body)
                    stores.push_back(s);
                else if (i.mayReadOrWriteMemory() || i.mayHaveSideEffects() || isa<CallBase>(i))
                    return false;
            }
            if (block == &bb && loads.size() != 2) return false;
        }
        if (loads.size() != 6 || stores.size() != 4 || loads.back()->getParent() != body ||
            !loads[4]->comesBefore(stores[0]) || !loads[5]->comesBefore(stores[1]))
            return false;
        auto gep = [&](unsigned k, unsigned bytes) -> GetElementPtrInst * {
            auto *p = dyn_cast<GetElementPtrInst>(loads[k]->getPointerOperand());
            return p && p->getNumIndices() == 1 && dl.getTypeAllocSize(p->getSourceElementType()) == bytes &&
                   loop->isLoopInvariant(p->getPointerOperand()) ? p : nullptr;
        };
        auto *cos = gep(0, 4), *sin = gep(1, 4), *b = gep(2, 1), *a = gep(4, 1);
        if (!cos || !sin || !a || !b || cos->getPointerOperand() != sin->getPointerOperand() ||
            a->getPointerOperand() != b->getPointerOperand())
            return false;
        auto *phase = cos->getOperand(1);
        Value *count;
        if (!match(phase, m_Mul(m_Specific(j), m_Shl(m_Value(count), m_One()))) ||
            !loop->isLoopInvariant(count) || !match(count, m_LShr(m_SpecificInt(n), m_Specific(stage))) ||
            !match(sin->getOperand(1), m_Select(m_ICmp(pred, m_Specific(phase), m_SpecificInt(n/2-1)),
                m_Add(m_Specific(phase), m_SpecificInt(uint32_t(0 - n/2))), m_Sub(m_SpecificInt(n/2), m_Specific(phase)))) ||
            pred != ICmpInst::ICMP_UGT || !match(a->getOperand(1), m_Shl(m_Specific(g), m_SpecificInt(3))) ||
            !match(b->getOperand(1), m_Shl(m_Add(m_Specific(g), m_Specific(half)), m_SpecificInt(3))))
            return false;
        for (unsigned k = 0; k < 4; ++k)
            if (stores[k]->getPointerOperand() != loads[k+2]->getPointerOperand() ||
                (k % 2 && !atWord(loads[k+2]->getPointerOperand(), loads[k+1]->getPointerOperand(), 1)))
                return false;
        Value *real, *imag;
        if (!match(stores[0]->getValueOperand(), m_FSub(m_Specific(loads[4]), m_Value(real))) ||
            !match(stores[1]->getValueOperand(), m_FSub(m_Specific(loads[5]), m_Value(imag))) ||
            !match(stores[2]->getValueOperand(), m_FAdd(m_Specific(real), m_Specific(loads[4]))) ||
            !match(stores[3]->getValueOperand(), m_FAdd(m_Specific(imag), m_Specific(loads[5]))) ||
            !match(real, m_FAdd(m_FMul(m_Specific(loads[0]), m_Specific(loads[2])),
                                m_FMul(m_Specific(loads[1]), m_Specific(loads[3])))) ||
            !match(imag, m_FSub(m_FMul(m_Specific(loads[0]), m_Specific(loads[3])),
                                m_FMul(m_Specific(loads[1]), m_Specific(loads[2])))))
            return false;

        // For a stride larger than n, only j < n enters the inner loop, once
        // each, with zero twiddle step. Never issue a zero-trip counter DO.
        // Distinct loop ends (PGR 4-46, 4-70); r and i remain separate products.
        cout << "asm volatile(\"I12 = %0; R8 = %1 + %1; R9 = %4; I0 = %3; I1 = %3;"
             << "R10 = R8 + %0; I13 = R10; R10 = R8 + R8; R10 = R10 - 1; M4 = R10;"
             << "R8 = %2 + %2; M0 = R8; R0 = R9 + R9; R0 = MIN(R0,%1); R10 = PASS %2; IF EQ R10 = R10 + 1;"
             << "LCNTR = R0, DO (PC,21) UNTIL LCE; R0 = ABS R9; M1 = R0; I4 = I12; I5 = I13;"
             << "R0 = DM(I0,M0); R1 = DM(M1,I1); LCNTR = R10, DO (PC,11) UNTIL LCE;"
             << "R4 = DM(0,I5); F11 = F0 * F4, R5 = DM(1,I5); F12 = F1 * F5, R2 = DM(0,I4);"
             // Finish the real rotation alongside the third multiply, then
             // store its difference while finishing the imaginary rotation.
             << "F5 = F0 * F5, F12 = F11 + F12; F4 = F1 * F4, R3 = DM(1,I4);"
             << "F2 = F2 + F12, F12 = F2 - F12; F5 = F5 - F4, DM(I5,1) = R12;"
             << "F3 = F3 + F5, F5 = F3 - F5; DM(I5,M4) = R5; DM(I4,1) = R2; DM(I4,M4) = R3;"
             << "MODIFY(I12,2); MODIFY(I13,2); R9 = R9 - R8;\" : : \"r\"(" << val(a->getPointerOperand())
             << "),\"r\"(" << val(half) << "),\"r\"(" << val(count) << "),\"r\"(" << val(cos->getPointerOperand())
             << "),\"r\"(" << n/2 << ") : \"I0\",\"I1\",\"I4\",\"I5\",\"I12\",\"I13\",\"M0\",\"M1\",\"M4\","
             << "\"R0\",\"R1\",\"R2\",\"R3\",\"R4\",\"R5\",\"R8\",\"R9\",\"R10\",\"R11\",\"R12\",\"memory\",\"cc\");\n";
        edge(*tail, exit);
        return true;
    }

    // Window adjacent ring samples and pack them at a bit-reversed index.
    // Keep the first store before the second ring load even if buffers overlap.
    // TRLC-LINKS: REQ-TC-1641
    bool windowPack(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        if (loop->getHeader() != &bb || loop->getNumBlocks() != 3 || llvm::range_size(bb.phis()) != 2)
            return false;
        auto *tail = branch->getSuccessor(0);
        auto *back = dyn_cast<CondBrInst>(tail->getTerminator());
        auto *pre = loop->getLoopPreheader();
        Value *rev;
        ConstantInt *bit;
        PHINode *a, *b;
        if (!pre || !back || tail != loop->getLoopLatch() || back->getSuccessor(0) != loop->getExitBlock() ||
            back->getSuccessor(1) != &bb || !matchReversedCarry(*branch, rev, bit, a, b) ||
            bit->getZExtValue() > (1u << 28))
            return false;
        auto *r = cast<PHINode>(&bb.front()), *n = cast<PHINode>(r->getNextNode());
        if (r != rev) std::swap(r, n);
        Value *end;
        CmpPredicate pred;
        if (r != rev || r->getIncomingValueForBlock(tail) != *a->user_begin() || !n->getType()->isIntegerTy(32) ||
            !match(n->getIncomingValueForBlock(tail), m_Add(m_Specific(n), m_One())) ||
            !match(back->getCondition(), m_ICmp(pred, m_Specific(n->getIncomingValueForBlock(tail)), m_Value(end))) ||
            pred != ICmpInst::ICMP_EQ || !loop->isLoopInvariant(end))
            return false;
        SmallVector<LoadInst *> loads;
        SmallVector<StoreInst *> stores;
        for (auto *block : loop->blocks()) {
            for (auto &i : *block) {
                if (llvm::any_of(i.users(), [&](User *u) { return !loop->contains(cast<Instruction>(u)); }))
                    return false;
                if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && l->getType()->isFloatTy() && block == &bb)
                    loads.push_back(l);
                else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple() && block == &bb)
                    stores.push_back(s);
                else if (i.mayReadOrWriteMemory() || i.mayHaveSideEffects() || isa<CallBase>(i))
                    return false;
            }
        }
        if (loads.size() != 4 || stores.size() != 2 || !loads[2]->comesBefore(stores[0]) ||
            !stores[0]->comesBefore(loads[3]))
            return false;
        GetElementPtrInst *p[4];
        for (unsigned i = 0; i < 4; ++i) {
            p[i] = dyn_cast<GetElementPtrInst>(loads[i]->getPointerOperand());
            if (!p[i] || p[i]->getNumIndices() != 1 || dl.getTypeAllocSize(p[i]->getSourceElementType()) != 4 ||
                !loop->isLoopInvariant(p[i]->getPointerOperand()) ||
                (i % 2 && p[i]->getPointerOperand() != p[i-1]->getPointerOperand()))
                return false;
        }
        auto *out = dyn_cast<GetElementPtrInst>(stores[0]->getPointerOperand());
        if (!out || out->getNumIndices() != 1 || dl.getTypeAllocSize(out->getSourceElementType()) != 1 ||
            !loop->isLoopInvariant(out->getPointerOperand()) || !match(out->getOperand(1), m_Shl(m_Specific(r), m_SpecificInt(3))) ||
            !atWord(stores[1]->getPointerOperand(), out, 1))
            return false;
        uint64_t size = 4 * bit->getZExtValue();
        Value *even, *odd, *frame;
        if (!match(p[0]->getOperand(1), m_Select(m_ICmp(pred, m_Specific(n), m_SpecificInt(size/4+1)),
                m_Value(even), m_Sub(m_SpecificInt(size), m_Deferred(even)))) || pred != ICmpInst::ICMP_SLT ||
            !match(even, m_NSWShl(m_Specific(n), m_One())) ||
            !match(p[1]->getOperand(1), m_Select(m_ICmp(pred, m_Value(odd), m_SpecificInt(size/2+1)),
                m_Deferred(odd), m_Sub(m_SpecificInt(size-1), m_Specific(even)))) || pred != ICmpInst::ICMP_SLT ||
            !match(odd, m_Or(m_Specific(even), m_One())) ||
            !match(p[2]->getOperand(1), m_And(m_Add(m_Value(frame), m_Specific(even)), m_SpecificInt(size-1))) ||
            !loop->isLoopInvariant(frame) ||
            !match(p[3]->getOperand(1), m_And(m_Add(m_Specific(frame), m_Specific(odd)), m_SpecificInt(size-1))))
            return false;
        for (unsigned i = 0; i < 2; ++i) {
            auto weight = m_FSub(m_SpecificFP(0.5), m_FMul(m_Specific(loads[i]), m_SpecificFP(0.5)));
            if (!match(stores[i]->getValueOperand(), m_FMul(weight, m_Specific(loads[i+2]))))
                return false;
        }

        // At the midpoint the even sample still goes forward but the odd
        // sample already reflects. Schedule both modifiers before use, and
        // separate the two BITREVs with the first product (PGR 6-25, 4-46).
        cout << "asm volatile(\"I0 = %0; I1 = %1; I4 = %4; R0 = %3 + %3; R1 = " << size-1
             << "; R2 = " << size/2 << "; R3 = %5 + R0; R4 = 0x3f000000; LCNTR = %6, DO (PC,27) UNTIL LCE;"
             << "R5 = R1 - R0; R6 = R5 + 1; R7 = R0 + 1; COMP(R0,R2); IF LE R6 = R0; IF LT R5 = R7;"
             << "M0 = R6; M1 = R5; R8 = I4; R8 = R8 + R8; R8 = R8 + %2, R5 = DM(M0,I0);"
             << "F5 = F5 * F4, R6 = DM(M1,I0); F6 = F6 * F4, I5 = R8; R8 = R3 AND R1;"
             << "R3 = R3 + 1, M2 = R8; R8 = R3 AND R1; R3 = R3 + 1, M4 = R8; BITREV(I4,0);"
             << "F5 = F4 - F5, R7 = DM(M2,I1); F5 = F5 * F7; BITREV(I4," << bit->getValue().reverseBits().getZExtValue()
             << "); F6 = F4 - F6, DM(0,I5) = R5; R7 = DM(M4,I1); F6 = F6 * F7; R0 = R0 + 1;"
             << "R0 = R0 + 1; DM(1,I5) = R6;\" : : \"r\"(" << val(p[0]->getPointerOperand())
             << "),\"r\"(" << val(p[2]->getPointerOperand()) << "),\"r\"(" << val(out->getPointerOperand())
             << "),\"r\"(" << name(n) << "),\"r\"(" << name(r) << "),\"r\"(" << val(frame) << "),\"r\"("
             << val(end) << "-" << name(n) << ") : \"I0\",\"I1\",\"I4\",\"I5\",\"M0\",\"M1\",\"M4\",\"M2\","
             << "\"R0\",\"R1\",\"R2\",\"R3\",\"R4\",\"R5\",\"R6\",\"R7\",\"R8\",\"memory\",\"cc\");\n";
        edge(*tail, loop->getExitBlock());
        return true;
    }

    // Skip runs of samples below or equal to a threshold, keeping the ordered
    // sum and index in registers. The scalar body handles the first hit or the
    // final sample. Its stores may change the bound, so re-enter via the header.
    // TRLC-LINKS: REQ-TC-1641
    void thresholdScan(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        auto *head = loop->getHeader(), *latch = loop->getLoopLatch();
        if (bb.size() != 5 || bb.getSinglePredecessor() != head || head->size() != 5 ||
            !latch || latch->size() != 2 || latch->getSingleSuccessor() != head ||
            branch->getSuccessor(1) != latch || branch->getSuccessor(0) == latch)
            return;
        auto *guard = dyn_cast<CondBrInst>(head->getTerminator());
        auto *k = dyn_cast<PHINode>(&head->front());
        auto *sum = k ? dyn_cast<PHINode>(k->getNextNode()) : nullptr;
        auto *limit = sum ? dyn_cast<LoadInst>(sum->getNextNode()) : nullptr;
        CmpPredicate pred;
        if (!guard || guard->getSuccessor(1) != &bb || guard->getSuccessor(0) != loop->getExitBlock() ||
            !limit || !limit->isSimple() || !loop->isLoopInvariant(limit->getPointerOperand()) ||
            !k->getType()->isIntegerTy(32) || !sum->getType()->isFloatTy() ||
            !match(guard->getCondition(), m_ICmp(pred, m_Specific(k), m_Specific(limit))) ||
            pred != ICmpInst::ICMP_SGT || !guard->getCondition()->hasOneUse() ||
            !match(k->getIncomingValueForBlock(latch), m_NSWAdd(m_Specific(k), m_One())) ||
            k->getIncomingValueForBlock(latch) != &latch->front())
            return;
        auto *ptr = dyn_cast<GetElementPtrInst>(&bb.front());
        auto *sample = ptr ? dyn_cast<LoadInst>(ptr->getNextNode()) : nullptr;
        Value *threshold;
        if (!sample || !sample->isSimple() || sample->getPointerOperand() != ptr ||
            ptr->getNumIndices() != 1 || ptr->getOperand(1) != k || !loop->isLoopInvariant(ptr->getPointerOperand()) ||
            dl.getTypeAllocSize(ptr->getSourceElementType()) != 4 ||
            sum->getIncomingValueForBlock(latch) != sample->getNextNode() ||
            !match(sample->getNextNode(), m_FAdd(m_Specific(sum), m_Specific(sample))) ||
            !match(branch->getCondition(), m_FCmp(pred, m_Specific(sample), m_Value(threshold))) ||
            pred != FCmpInst::FCMP_OGT || !loop->isLoopInvariant(threshold))
            return;
        // Never load LCNTR with zero. A loop abort must precede the last
        // three instructions, and must leave the matching sample unconsumed.
        cout << "asm volatile(\"R0 = %2 + %0; R0 = %3 - %0, I4 = R0; IF EQ JUMP (PC,8); "
                "LCNTR = R0, DO (PC,6) UNTIL LCE; R0 = DM(I4,1); COMP(%F4,F0); IF LT JUMP (PC,4) (LA); "
                "%F1 = %F1 + F0; %0 = %0 + 1; NOP;\" : \"+r\"(" << name(k) << "),\"+r\"(" << name(sum)
             << ") : \"r\"(" << val(ptr->getPointerOperand()) << "),\"r\"(" << name(limit) << "),\"r\"(" << val(threshold)
             << ") : \"I4\",\"R0\",\"memory\");\n";
    }

    // A partial DIF stage stops at either the next twiddle or the caller's
    // budget. Both the sample index and the remaining count escape the loop.
    // TRLC-LINKS: REQ-TC-1641
    bool budgetedButterflies(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        if (loop->getHeader() != &bb || loop->getNumBlocks() != 2 ||
            branch->getSuccessor(1) != loop->getExitBlock())
            return false;
        auto *body = branch->getSuccessor(0);
        if (body != loop->getLoopLatch() || body->getSingleSuccessor() != &bb)
            return false;
        Value *index, *limit, *budget, *stride, *half;
        CmpPredicate p, q;
        if (!match(branch->getCondition(), m_Select(m_ICmp(p, m_Value(index), m_Value(limit)),
                    m_ICmp(q, m_Value(budget), m_Zero()), m_Zero())) ||
            p != ICmpInst::ICMP_SLT || q != ICmpInst::ICMP_NE || !loop->isLoopInvariant(limit))
            return false;
        auto *g = dyn_cast<PHINode>(index), *left = dyn_cast<PHINode>(budget);
        if (!g || !left || g == left || g->getParent() != &bb || left->getParent() != &bb ||
            !g->getType()->isIntegerTy(32) || !left->getType()->isIntegerTy(32) ||
            !match(g->getIncomingValueForBlock(body), m_Add(m_Specific(g), m_Value(stride))) ||
            !match(stride, m_Shl(m_Value(half), m_One())) || !loop->isLoopInvariant(stride) ||
            !match(left->getIncomingValueForBlock(body), m_Add(m_Specific(left), m_AllOnes())))
            return false;
        SmallVector<LoadInst *> x;
        SmallVector<StoreInst *> stores;
        auto *within = cast<SelectInst>(branch->getCondition())->getCondition();
        for (auto *block : {&bb, body}) {
            for (auto &i : *block) {
                if (&i == g || &i == left || &i == within) continue;
                if (isa<PHINode, CallBase>(i) || llvm::any_of(i.users(), [&](User *u) {
                        return !loop->contains(cast<Instruction>(u)); }))
                    return false;
                if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && l->getType()->isFloatTy() &&
                    block == body && stores.empty())
                    x.push_back(l);
                else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple() && block == body)
                    stores.push_back(s);
                else if (i.mayReadOrWriteMemory() || i.mayHaveSideEffects())
                    return false;
            }
        }
        if (x.size() != 4 || stores.size() != 4) return false;
        for (unsigned k = 0; k < 4; ++k)
            if (stores[k]->getPointerOperand() != x[k]->getPointerOperand() ||
                (k % 2 && !atWord(x[k]->getPointerOperand(), x[k-1]->getPointerOperand(), 1)))
                return false;
        auto *a = dyn_cast<GetElementPtrInst>(x[0]->getPointerOperand());
        auto *b = dyn_cast<GetElementPtrInst>(x[2]->getPointerOperand());
        if (!a || !b || a->getNumIndices() != 1 || b->getNumIndices() != 1 ||
            !a->getSourceElementType()->isIntegerTy(8) || !b->getSourceElementType()->isIntegerTy(8) ||
            a->getPointerOperand() != b->getPointerOperand() || !loop->isLoopInvariant(a->getPointerOperand()) ||
            !match(a->getOperand(1), m_Shl(m_Specific(g), m_SpecificInt(3))) ||
            !match(b->getOperand(1), m_Shl(m_Add(m_Specific(g), m_Specific(half)), m_SpecificInt(3))))
            return false;
        Value *c, *s, *dr, *di;
        if (!match(stores[0]->getValueOperand(), m_FAdd(m_Specific(x[0]), m_Specific(x[2]))) ||
            !match(stores[1]->getValueOperand(), m_FAdd(m_Specific(x[1]), m_Specific(x[3]))) ||
            !match(stores[2]->getValueOperand(), m_FAdd(m_FMul(m_Value(c), m_Value(dr)), m_FMul(m_Value(s), m_Value(di)))) ||
            !match(stores[3]->getValueOperand(), m_FSub(m_FMul(m_Specific(c), m_Specific(di)), m_FMul(m_Specific(s), m_Specific(dr)))) ||
            !match(dr, m_FSub(m_Specific(x[0]), m_Specific(x[2]))) ||
            !match(di, m_FSub(m_Specific(x[1]), m_Specific(x[3]))) ||
            !loop->isLoopInvariant(c) || !loop->isLoopInvariant(s))
            return false;

        // The two pointers advance by twice the complex stride. Arithmetic DO
        // samples flags three instructions before the end (PGR 4-53). A zero
        // countdown already sets GE; otherwise compare the updated index.
        cout << "if ((int)" << name(g) << "<(int)" << val(limit) << " && " << name(left) << ") {\n"
             << "asm volatile(\"R0 = %0 + %0; R0 = %2 + R0; R1 = R0 + %3, I4 = R0; I5 = R1; "
                "R2 = %3 + %3; R2 = R2 - 1; M4 = R2; DO (PC,15) UNTIL GE; "
                "%0 = %0 + %3, R0 = DM(0,I4); R1 = DM(1,I4); R2 = DM(0,I5); R3 = DM(1,I5); "
                "F0 = F0 + F2, F2 = F0 - F2; F1 = F1 + F3, F3 = F1 - F3; "
                "F0 = %F5 * F2, DM(I4,1) = R0; F1 = %F6 * F3, DM(I4,M4) = R1; "
                "F3 = %F5 * F3; F2 = %F6 * F2; %1 = %1 - 1; IF NE COMP(%0,%4); "
                "F0 = F0 + F1; F1 = F3 - F2, DM(I5,1) = R0; DM(I5,M4) = R1;\" : \"+r\"("
             << name(g) << "),\"+r\"(" << name(left) << ") : \"r\"(" << val(a->getPointerOperand())
             << "),\"r\"(" << val(stride) << "),\"r\"(" << val(limit) << "),\"r\"(" << val(c) << "),\"r\"(" << val(s)
             << ") : \"I4\",\"I5\",\"M4\",\"R0\",\"R1\",\"R2\",\"R3\",\"cc\",\"memory\");\n}\n";
        if (!within->hasOneUse())
            cout << name(within) << "=(int)" << name(g) << "<(int)" << val(limit) << ";\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Pack a Hann-windowed ring into complex samples. Compute the next
    // reflected table index alongside the two stores, without loading ahead:
    // an output may overlap the ring or the table.
    // TRLC-LINKS: REQ-TC-1641
    bool windowRing(BasicBlock &bb, Loop *loop, CondBrInst *branch) {
        using namespace PatternMatch;
        auto *body = branch->getSuccessor(1);
        if (loop->getHeader() != &bb || bb.size() != 4 || branch->getSuccessor(0) != loop->getExitBlock() ||
            loop->getLoopLatch() != body || body->getSinglePredecessor() != &bb || body->getSingleSuccessor() != &bb ||
            body->size() != 20 || !branch->getCondition()->hasOneUse())
            return false;
        auto *count = loop->getCanonicalInductionVariable();
        auto *pos = dyn_cast<PHINode>(count == &bb.front() ? count->getNextNode() : &bb.front());
        ConstantInt *n;
        CmpPredicate pred;
        if (!pos || !count || !pos->getType()->isIntegerTy(32) ||
            !count->getType()->isIntegerTy(32) || !match(pos->getIncomingValueForBlock(body), m_NSWAdd(m_Specific(pos), m_One())) ||
            !match(branch->getCondition(), m_ICmp(pred, m_Specific(count), m_ConstantInt(n))) ||
            pred != ICmpInst::ICMP_EQ || n->getZExtValue() < 4 || n->getZExtValue() > 65535)
            return false;
        SmallVector<LoadInst *, 2> loads;
        SmallVector<StoreInst *, 2> stores;
        for (auto &i : *body) {
            if (llvm::any_of(i.users(), [&](User *u) { return !loop->contains(cast<Instruction>(u)); }))
                return false;
            if (auto *l = dyn_cast<LoadInst>(&i); l && l->isSimple() && stores.empty() && l->getType()->isFloatTy())
                loads.push_back(l);
            else if (auto *s = dyn_cast<StoreInst>(&i); s && s->isSimple())
                stores.push_back(s);
            else if (i.mayReadFromMemory() || i.mayHaveSideEffects())
                return false;
        }
        if (loads.size() != 2 || stores.size() != 2 || !match(stores[1]->getValueOperand(), m_PosZeroFP()) ||
            !stores[1]->getValueOperand()->getType()->isFloatTy() ||
            !atWord(stores[1]->getPointerOperand(), stores[0]->getPointerOperand(), 1) ||
            !match(stores[0]->getValueOperand(), m_FMul(m_Specific(loads[0]),
                m_FSub(m_SpecificFP(0.5), m_FMul(m_Specific(loads[1]), m_SpecificFP(0.5))))))
            return false;
        auto stream = [&](Value *p, unsigned stride) -> GetElementPtrInst * {
            auto *g = dyn_cast<GetElementPtrInst>(p);
            return g && g->getNumIndices() == 1 && dl.getTypeAllocSize(g->getSourceElementType()) == stride &&
                   loop->isLoopInvariant(g->getPointerOperand()) ? g : nullptr;
        };
        auto *ring = stream(loads[0]->getPointerOperand(), 4), *table = stream(loads[1]->getPointerOperand(), 4);
        auto *dst = stream(stores[0]->getPointerOperand(), 1);
        Value *origin;
        ConstantInt *mask;
        if (!ring || !table || !dst || !match(dst->getOperand(1), m_Shl(m_Specific(pos), m_SpecificInt(3))) ||
            !match(ring->getOperand(1), m_And(m_c_Add(m_Specific(pos), m_Value(origin)), m_ConstantInt(mask))) ||
            !loop->isLoopInvariant(origin))
            return false;
        uint64_t size = mask->getZExtValue() + 1;
        if (size < 2 || size > (1u << 30) || !isPowerOf2_64(size) ||
            !match(table->getOperand(1), m_Select(m_ICmp(pred, m_Specific(pos), m_SpecificInt(size/2+1)),
                m_Specific(pos), m_NSWSub(m_SpecificInt(size), m_Specific(pos)))) || pred != ICmpInst::ICMP_SLT)
            return false;
        cout << "asm volatile(\"I0 = %1; I4 = %2; R0 = %0 + %0; R0 = R0 + %3; I5 = R0; R2 = " << size
             << "; R3 = " << size-1 << "; R4 = 0x3f000000; R5 = 0; R0 = %4 + %0; R9 = R2 - %0; R9 = MIN(R9,%0); "
             << "LCNTR = " << n->getZExtValue() << ", DO (PC,9) UNTIL LCE; R8 = R0 AND R3, M4 = R9; "
                "R0 = R0 + 1, M0 = R8; %0 = %0 + 1; R9 = DM(M4,I4); F9 = F9 * F4, R8 = DM(M0,I0); "
                "F9 = F4 - F9; F8 = F8 * F9; R9 = R2 - %0, DM(I5,M6) = R8; R9 = MIN(R9,%0), DM(I5,M6) = R5;\" : \"+r\"("
             << name(pos) << ") : \"r\"(" << val(ring->getPointerOperand()) << "),\"r\"(" << val(table->getPointerOperand())
             << "),\"r\"(" << val(dst->getPointerOperand()) << "),\"r\"(" << val(origin)
             << ") : \"I0\",\"I4\",\"I5\",\"M0\",\"M4\",\"R0\",\"R2\",\"R3\",\"R4\",\"R5\",\"R8\",\"R9\",\"memory\");\n"
             << name(count) << "=" << val(n) << ";\n";
        edge(bb, loop->getExitBlock());
        return true;
    }

    // Keep loads and stores in order even when the two buffers alias.
    // TRLC-LINKS: REQ-TC-1641
    bool transferLoop(BasicBlock &bb) {
        auto *branch = dyn_cast<CondBrInst>(bb.getTerminator());
        if (!branch)
            return false;
        auto *loop = analyses.getResult<LoopAnalysis>(*bb.getParent()).getLoopFor(&bb);
        if (!loop || !loop->getExitBlock())
            return false;
        if (windowPack(bb, loop, branch) || budgetedButterflies(bb, loop, branch) ||
            butterflyStage(bb, loop, branch) ||
            pretestedStores(bb, loop, branch) || countedLoop(bb, loop, branch) ||
            ringGather(bb, loop, branch) || nullableSum(bb, loop, branch) || windowRing(bb, loop, branch))
            return true;
        if (loop->getNumBlocks() != 1) {
            if (loop->getHeader() == &bb && loop->getNumBlocks() == 5 && loop->getSubLoops().size() == 1) {
                auto *inner = loop->getSubLoops().front();
                if (inner->getNumBlocks() == 1 && inner->getExitBlock() &&
                    floatLoop(*inner->getHeader(), inner, analyses.getResult<ScalarEvolutionAnalysis>(*bb.getParent()), loop))
                    return true;
            }
            thresholdScan(bb, loop, branch);
            return false;
        }
        if (branch->getSuccessor(0) != &bb && branch->getSuccessor(1) != &bb)
            return false;
        auto &se = analyses.getResult<ScalarEvolutionAnalysis>(*bb.getParent());
        bool small = bb.getParent()->hasOptSize();
        if (spectrumPower(bb, loop, branch) || floatLoop(bb, loop, se) || wrappedDots(bb, loop, se) || ringExchange(bb, loop, se))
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
        // Consecutive elements are distinct for a nonzero word stride. Pair
        // the multiply with the next read, peeling the last to avoid overread.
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
                string op = side ? "F1 = %F1 * F0" : "F1 = F0 * %F1";
                string step = op + ", R0 = DM(" + to_string(stride) + ",I4); DM(I4," + to_string(stride) + ") = R1;";
                cout << "asm volatile(\"I4 = %0; R0 = DM(0,I4);";
                if (!(n & 1))
                    cout << step;
                cout << "LCNTR = " << (n-1)/2 << ", DO (PC,4) UNTIL LCE;" << step << step;
                cout << op << "; DM(0,I4) = R1;\" : : \"r\"(" << expr(*ptr) << "),\"r\"("
                     << val(factor) << ") : \"R0\",\"R1\",\"I4\",\"memory\");\n";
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
        bool copy = small && load && !conversion && !scale && in == 1 && out == 1;
        if (copy && bb.getParent()->hasFnAttribute(Attribute::Hot)) {
            // A pair of individual accesses can be disjoint even for dst = src + 1.
            // Only read ahead when the complete streams are independent.
            auto &aa = analyses.getResult<AAManager>(*bb.getParent());
            auto span = LocationSize::beforeOrAfterPointer();
            if (aa.isNoAlias(MemoryLocation::get(load).getWithNewSize(span),
                             MemoryLocation::get(store).getWithNewSize(span))) {
                // Scalar DM/PM transfers use the old R0 (PGR 9-4..9-7), including
                // for external buffers where a SIMD transfer would lose a word.
                cout << "asm volatile(\"I4 = %0; I12 = %1; R0 = PM(I12,M14); LCNTR = " << n - 1
                     << ", DO (PC,1) UNTIL LCE; DM(I4,M6) = R0, R0 = PM(I12,M14); DM(I4,1) = R0;\""
                     << " : : \"r\"(" << val(store->getPointerOperand()) << "),\"r\"(" << val(load->getPointerOperand())
                     << ") : \"R0\",\"I4\",\"I12\",\"memory\");\n";
                edge(bb, loop->getExitBlock());
                return true;
            }
        }
        // Short top-level copies can use caller-saved I12 instead of saving I5.
        bool pm = copy &&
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
    // TRLC-LINKS: REQ-TC-1641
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
    // TRLC-LINKS: REQ-TC-1641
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
        if (!addr || addr->getParent() != loop->getHeader() || addr->getNumIndices() != 1 || !addr->isInBounds())
            return false;
        auto *base = addr->getPointerOperand();
        auto stride = dl.getTypeAllocSize(addr->getSourceElementType());
        // Nested descriptor walks otherwise multiply the index on every visit.
        if (stride == 4 ? !isa<Argument>(base) :
            (stride < 8 || stride % 4 || stride > INT32_MAX / count->getZExtValue() ||
             loop->isInnermost() || !loop->isLoopInvariant(base)))
            return false;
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

    // The bridge's memcpy counts words, and unlike memmove its ranges cannot overlap.
    // TRLC-LINKS: REQ-TC-1641
    unsigned copyWords(CallInst &c) {
        auto *fn = c.getCalledFunction();
        if (!fn || !fn->isDeclaration() || fn->getName() != "memcpy" || c.arg_size() != 3 ||
            !c.use_empty())
            return 0;
        auto *n = dyn_cast<ConstantInt>(c.getArgOperand(2));
        return n && n->getLimitedValue() >= 4 && n->getLimitedValue() <= 32 ? n->getZExtValue() : 0;
    }

    // TRLC-LINKS: REQ-TC-1641
    bool pipelineCopy(CallInst &c, SmallPtrSetImpl<Instruction *> &skip) {
        unsigned n = copyWords(c);
        if (!n)
            return false;
        unsigned depth = analyses.getResult<LoopAnalysis>(*c.getFunction()).getLoopDepth(c.getParent());
        if (depth <= 1 && isa<LoadInst>(c.getArgOperand(0)) && isa<LoadInst>(c.getArgOperand(1))) {
            cout << "asm volatile(\"I12 = %0; I13 = %1; LCNTR = " << n
                 << ", DO (PC,2) UNTIL LCE; R0 = PM(I12,1); PM(I13,1) = R0;\""
                 << " : : \"r\"(" << val(c.getArgOperand(1)) << "),\"r\"(" << val(c.getArgOperand(0))
                 << ") : \"I12\",\"I13\",\"R0\",\"memory\");\n";
            return true;
        }
        auto *dst = dyn_cast<GlobalVariable>(c.getArgOperand(0));
        if (depth < 2 && !(depth == 1 && dst && dst->getSection() == ".pmdata"))
            return false;
        // Type 1 transfers store the old R0 while loading its successor (PGR 9-4..9-7).
        // For indirect inputs copied into an argument's workspace, put the
        // stream on PM so repeated fetch conflicts can hit the instruction cache.
        bool pmRead = isa<LoadInst>(getUnderlyingObject(c.getArgOperand(1))) &&
                      isa<Argument>(getUnderlyingObject(c.getArgOperand(0)));
        // Prime the next DM cursor during the first cursor's write latency.
        // Only move address setup: the copies themselves may depend on each other.
        auto *next = dyn_cast_or_null<CallInst>(c.getNextNode());
        unsigned m = pmRead && next ? copyWords(*next) : 0;
        auto *indirect = dyn_cast<LoadInst>(c.getArgOperand(1));
        if (m && isa<GlobalVariable>(getUnderlyingObject(next->getArgOperand(0))) &&
            indirect && indirect->isSimple() && indirect->hasOneUse() && indirect == c.getPrevNode()) {
            // Load the stream pointer directly into DAG2. Only fold an adjacent
            // ordinary load so no intervening store can change the pointer.
            cout << "asm volatile(\"I4 = %0; I12 = %3; I13 = DM(0,I4);"
                 << "I4 = %1; I5 = %2; R0 = PM(I13,M14); LCNTR = " << n - 1
                 << ", DO (PC,1) UNTIL LCE; DM(I4,M6) = R0, R0 = PM(I13,M14); DM(I4,1) = R0;"
                 << "R0 = DM(I5,M6); LCNTR = " << m - 1
                 << ", DO (PC,1) UNTIL LCE; R0 = DM(I5,M6), PM(I12,M14) = R0; PM(I12,1) = R0;\""
                 << " : : \"r\"(" << val(indirect->getPointerOperand()) << "),\"r\"(" << val(c.getArgOperand(0))
                 << "),\"r\"(" << val(next->getArgOperand(1)) << "),\"r\"(" << val(next->getArgOperand(0))
                 << ") : \"I4\",\"I5\",\"I12\",\"I13\",\"R0\",\"memory\");\n";
            skip.insert(next);
            return true;
        }
        const char *load = pmRead ? "R0 = PM(I13,M14)" : "R0 = DM(I4,M6)";
        cout << "asm volatile(\"" << (pmRead ? "I13 = %0; I4 = %1; " : "I4 = %0; I13 = %1; ")
             << load << "; LCNTR = " << n - 1 << ", DO (PC,1) UNTIL LCE; "
             << (pmRead ? "DM(I4,M6) = R0, R0 = PM(I13,M14); DM(I4,1) = R0;\""
                        : "R0 = DM(I4,M6), PM(I13,M14) = R0; PM(I13,1) = R0;\"")
             << " : : \"r\"(" << val(c.getArgOperand(1)) << "),\"r\"(" << val(c.getArgOperand(0))
             << ") : \"I4\",\"I13\",\"R0\",\"memory\");\n";
        return true;
    }

    // Interpolate two adjacent ring samples. Use a single base and overlap
    // the first load with the conversion of the integral sample position.
    // TRLC-LINKS: REQ-TC-1641
    Instruction *ringInterpolation(LoadInst *a) {
        using namespace PatternMatch;
        auto *p = dyn_cast<GetElementPtrInst>(a->getPointerOperand());
        auto *q = dyn_cast_or_null<GetElementPtrInst>(a->getNextNode());
        if (!p || !q || !a->isSimple() || !a->getType()->isFloatTy() || !a->hasNUses(2) ||
            p->getPointerOperand() != q->getPointerOperand() || p->getNumIndices() != 1 || q->getNumIndices() != 1 ||
            dl.getTypeAllocSize(p->getSourceElementType()) != 4 || dl.getTypeAllocSize(q->getSourceElementType()) != 4)
            return nullptr;
        auto *b = dyn_cast_or_null<LoadInst>(q->getNextNode());
        if (!b || !b->isSimple() || b->getPointerOperand() != q || !b->hasOneUse() || !q->hasOneUse())
            return nullptr;
        Value *pos, *length;
        auto *index = p->getOperand(1);
        auto *wrap = dyn_cast<SelectInst>(q->getOperand(1));
        CmpPredicate pred;
        if (!index->getType()->isIntegerTy(32) || !match(index, m_FPToSI(m_Value(pos))) ||
            !pos->getType()->isFloatTy() || !wrap || !match(wrap->getFalseValue(), m_Zero()) ||
            !match(wrap->getTrueValue(), m_Add(m_Specific(index), m_One())) ||
            !match(wrap->getCondition(), m_ICmp(pred, m_Specific(wrap->getTrueValue()), m_Value(length))) ||
            pred != ICmpInst::ICMP_SLT)
            return nullptr;
        auto *diff = b->getNextNode();
        if (!diff || !diff->hasOneUse() || !match(diff, m_FSub(m_Specific(b), m_Specific(a))))
            return nullptr;
        auto *product = diff->getNextNode();
        if (!product || !product->hasOneUse() || !match(product, m_FMul(
                m_FSub(m_Specific(pos), m_SIToFP(m_Specific(index))), m_Specific(diff))))
            return nullptr;
        auto *sum = product->getNextNode();
        if (!sum || !match(sum, m_FAdd(m_Specific(a), m_Specific(product))))
            return nullptr;
        cout << "asm volatile(\"R2 = %2; R0 = TRUNC F2, I4 = %1; R1 = R0 + 1, M4 = R0;"
                " COMP(R1,%3); IF GE R1 = R1 XOR R1; F0 = FLOAT R0, R8 = DM(M4,I4);"
                " F0 = RND F0, M4 = R1; F2 = F2 - F0; R1 = DM(M4,I4);"
                " F1 = F1 - F8; F1 = F2 * F1; F1 = F8 + F1; %0 = R1;\" : \"=r\"(" << name(sum)
             << ") : \"r\"(" << val(p->getPointerOperand()) << "),\"r\"(" << val(pos) << "),\"r\"(" << val(length)
             << ") : \"R0\",\"R1\",\"R2\",\"R8\",\"I4\",\"M4\",\"memory\");\n";
        return sum;
    }

    // A pre-tested two-channel reduction visits its header three times.
    // TRLC-LINKS: REQ-TC-1641
    bool channelPeaks(Loop *loop) {
        auto *idx = loop->getCanonicalInductionVariable();
        auto *latch = loop->getLoopLatch();
        if (!idx || !latch || loop->getSubLoops().size() != 1 || loop->getNumBlocks() != 5 ||
            loop->getExitingBlock() != loop->getHeader())
            return false;
        auto *inc = cast<Instruction>(idx->getIncomingValueForBlock(latch));
        auto *store = dyn_cast_or_null<StoreInst>(inc->getPrevNode());
        auto *peak = store ? dyn_cast<PHINode>(store->getValueOperand()) : nullptr;
        if (!peak || !store->isSimple() || !peak->getType()->isFloatTy() ||
            peak->getParent() != loop->getSubLoops().front()->getHeader())
            return false;
        auto *g = dyn_cast<GetElementPtrInst>(store->getPointerOperand());
        return g && g->getNumIndices() == 1 && g->getOperand(1) == idx && isa<AllocaInst>(g->getPointerOperand());
    }

    // TRLC-LINKS: REQ-TC-1641
    void splitChannels(Function &f) {
        auto &loops = analyses.getResult<LoopAnalysis>(f);
        auto &se = analyses.getResult<ScalarEvolutionAnalysis>(f);
        for (auto *loop : loops) {
            if (!loop->isLoopSimplifyForm() || !loop->isSafeToClone() ||
                llvm::any_of(loop->blocks(), [](BasicBlock *bb) { return bb->size() > 8; }))
                continue;
            unsigned trips = se.getSmallConstantTripCount(loop);
            bool copy = trips == 2 && loop->getNumBlocks() == 3 && llvm::any_of(loop->blocks(), [&](BasicBlock *bb) {
                auto *c = dyn_cast<CallInst>(&bb->front());
                return bb->size() == 2 && c && copyWords(*c);
            });
            if (!copy && !(trips == 3 && channelPeaks(loop)))
                continue;
            auto &dt = analyses.getResult<DominatorTreeAnalysis>(f);
            auto &tti = analyses.getResult<TargetIRAnalysis>(f);
            auto &ac = analyses.getResult<AssumptionAnalysis>(f);
            if (UnrollLoop(loop, {.Count = trips, .Force = true}, &loops, &se, &dt, &ac, &tti, nullptr, false) !=
                LoopUnrollResult::Unmodified) {
                analyses.invalidate(f, PreservedAnalyses::none());
                if (!copy)
                    analyses.invalidate(f, SROAPass(SROAOptions()).run(f, analyses));
                return;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1641
    void function(Function &f) {
        splitChannels(f);
        reuseEntryLoads(f);
        bool changed = false;
        for (auto *loop : analyses.getResult<LoopAnalysis>(f).getLoopsInPreorder())
            changed |= useCursor(loop);
        if (changed)
            analyses.invalidate(f, PreservedAnalyses::none());
        ringHeads.clear();
        for (auto *loop : analyses.getResult<LoopAnalysis>(f).getLoopsInPreorder())
            if (loop->getNumBlocks() == 1 && loop->getExitBlock() && isa<CondBrInst>(loop->getHeader()->getTerminator()))
                ringExchange(*loop->getHeader(), loop, analyses.getResult<ScalarEvolutionAnalysis>(f), true);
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
                if (auto *c = dyn_cast<CallInst>(&i); c && (reverseDigits(*c) || (!space && pipelineCopy(*c, skip))))
                    continue;
                if (!f.hasOptSize() && (isa<LoadInst>(i) || i.getOpcode() == Instruction::Add)) {
                    if (auto *end = ringTransfer(&i)) {
                        it = end->getIterator();
                        continue;
                    }
                }
                if (auto *load = dyn_cast<LoadInst>(&i)) {
                    if (auto *end = ringInterpolation(load)) {
                        it = end->getIterator();
                        continue;
                    }
                    if (speed) {
                        if (auto *end = walsh8(load)) {
                            it = end->getIterator();
                            continue;
                        }
                    }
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
                if (auto *count = boundedCount(dyn_cast<SelectInst>(&i))) {
                    auto *bound = cast<ICmpInst>(i.getOperand(0));
                    cout << "asm volatile(\"COMP(%1,%2); %0 = %3; IF GE %0 = %0 XOR %0;\" : \"=r\"("
                         << name(&i) << ") : \"r\"(" << val(bound->getOperand(0)) << "),\"r\"("
                         << val(bound->getOperand(1)) << "),\"r\"(" << val(count) << ") : \"cc\");\n";
                    continue;
                }
                if (isa<CondBrInst, UncondBrInst>(i)) {
                    if (auto *b = dyn_cast<CondBrInst>(&i)) {
                        if (negativeWrap(*b) || reversedCarry(*b))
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

    // TRLC-LINKS: REQ-TC-1641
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

    // TRLC-LINKS: REQ-TC-1641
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

// TRLC-LINKS: REQ-TC-1641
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
