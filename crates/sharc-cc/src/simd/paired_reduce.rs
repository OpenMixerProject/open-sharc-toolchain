// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Ordered binary32 sums of squares, one independent channel per processing element.

use crate::mir::{Addr, Comp, MFunc, Op2, Reg, MI};

// TRLC-LINKS: REQ-TC-054, REQ-TC-221
/// The caller enables SIMD, seeds both halves of `acc`, and executes `refill`
/// once before entry. Each row cursor advances by two words per load. The swap
/// transposes the loaded rows into successive samples (PGR 6-26, 9-22).
/// `count` includes the preloaded pair. Leave both sums in `acc` in SIMD mode.
pub(crate) fn paired_ordered_squares(
    mf: &mut MFunc,
    samples: [Reg; 2],
    acc: Reg,
    scratch: [Reg; 2],
    count: u16,
    refill: [MI; 3],
) -> Option<Vec<MI>> {
    let [a, b] = samples;
    let [x, y] = scratch;
    let regs = [a, b, acc, x, y];
    if count < 4
        || !count.is_multiple_of(2)
        || regs
            .iter()
            .enumerate()
            .any(|(i, r)| !matches!(r, Reg::R(0..=15)) || regs[..i].contains(r))
    {
        return None;
    }
    let [first, second, swap] = refill;
    let cursor = |load: &MI, sample| match load {
        MI::Ld(dst, _, Addr::Post(i @ Reg::I(0..=15), Reg::M(0..=15)))
            if *dst == sample && crate::bundle::move_kind(mf, load).is_some() =>
        {
            Some(*i)
        }
        _ => None,
    };
    if cursor(&first, a)? == cursor(&second, b)? || swap != MI::Swap(b, a) {
        return None;
    }

    let end = mf.new_label();
    let square = |dst, src| MI::Comp(None, Comp::Op2(Op2::FMul, dst, src, src));
    let add = |src| MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, src));
    // A multifunction instruction reads the old sample before its parallel
    // load writes the next pair. Drain without reading beyond either row.
    Some(vec![
        MI::Do(Reg::LoopImm(count / 2 - 1), end),
        MI::Multi(vec![square(x, a), first]),
        MI::Multi(vec![square(y, b), second]),
        MI::Multi(vec![add(x), swap]),
        add(y),
        MI::LoopEnd(end),
        square(x, a),
        square(y, b),
        add(x),
        add(y),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simd::paired_ordered_squares;
    use sharc_bench::simrun::{build_for, run};
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-054
    #[test]
    fn paired_energy_preserves_each_seeds_rounding_order() {
        let [a, b, acc, x, y] = [2, 3, 0, 8, 9].map(Reg::R);
        let refill = [
            MI::Ld(a, true, Addr::Post(Reg::I(14), Reg::M(12))),
            MI::Ld(b, true, Addr::Post(Reg::I(15), Reg::M(12))),
            MI::Swap(b, a),
        ];
        let mut mf = MFunc::default();
        let reduce = |mf: &mut MFunc, count| {
            paired_ordered_squares(mf, [a, b], acc, [x, y], count, refill.clone())
        };
        assert!(reduce(&mut mf, 2).is_none());
        assert!(reduce(&mut mf, 5).is_none());
        let mut reversed = refill.clone();
        reversed[2] = MI::Swap(a, b);
        assert!(paired_ordered_squares(&mut mf, [a, b], acc, [x, y], 4, reversed).is_none());
        for count in [4, 16] {
            // Each unit square rounds away separately at 2^24. A pairwise
            // sum or a horizontal merge would change the first result.
            let left = [1.0f32; 16];
            let right = std::array::from_fn::<_, 16, _>(|i| i as f32 - 3.25);
            let words = |row: &[f32]| {
                row.iter()
                    .map(|v| format!(".word 0x{:x};\n", v.to_bits()))
                    .collect::<String>()
            };
            let body = reduce(&mut mf, count).unwrap();
            mf.insts = vec![MI::SimdOn(vec![(acc, Reg::R(8))], 0)];
            mf.insts.extend(refill.clone());
            mf.insts.extend(body);
            mf.insts.extend([MI::SimdOff(0), MI::FromS(Reg::R(1), acc)]);
            crate::peep::finish_loops(&mut mf);
            let code = mf
                .insts
                .iter()
                .map(|m| {
                    format!(
                        "{}{}\n",
                        m.asm("probe"),
                        if matches!(m, MI::Label(_)) { "" } else { ";" }
                    )
                })
                .collect::<String>();
            let asm = format!(
                ".section .data;
left:
{}right:
{}
.section .text;
.global probe;
probe:
I14 = left; I15 = right; M12 = 2; R0 = R4;
{code}
I12 = DM(-1, I6); JUMP (M14, I12) (DB); NOP; RFRAME;",
                words(&left),
                words(&right)
            );
            for cpu in [Cpu::Adsp2137x, Cpu::Adsp21489] {
                let exe = build_for(&asm, "probe", cpu).unwrap();
                let (l, r, _, _) =
                    run(&exe, &[16777216f32.to_bits(), 0.5f32.to_bits()], 0).unwrap();
                let expected = right[..usize::from(count)]
                    .iter()
                    .fold(0.5f32, |s, v| s + v * v);
                assert_eq!(
                    (l, r),
                    (16777216f32.to_bits(), expected.to_bits()),
                    "{cpu:?}, {count}"
                );
            }
        }
    }
}
