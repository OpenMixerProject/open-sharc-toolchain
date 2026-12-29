// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Startup must clear per-object BSS again without reloading the executable.

mod simrun;

// TRLC-LINKS: REQ-TC-1622
#[test]
fn compact_register_updates_keep_order_and_unmasked_bits() {
    let mut src = String::from("void setup(void) {\n");
    let mut expected = [0xa5a5a5a5u32, 0x12345678];
    for i in 0..25 {
        let addr = 0xb9700 + i % 2;
        let mask = !(15u32 << (4 * (i % 8)));
        let bits = (i % 5) << (4 * (i % 8));
        src.push_str(&format!(
            "*(volatile unsigned*){addr} = (*(volatile unsigned*){addr} & {mask}u) | {bits}u;\n"
        ));
        let x = &mut expected[(i % 2) as usize];
        *x = (*x & mask) | bits;
    }
    src.push('}');
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-21371".into(), "-Os".into()]).unwrap();
    let main = "extern void setup(void); int main(void) {
        volatile unsigned *p = (volatile unsigned *)0xb9700;
        p[0] = 0xa5a5a5a5; p[1] = 0x12345678; setup(); return 0; }";
    let (_, _, sim, exe) =
        simrun::run_c_program_opts(&[("init.c", &src), ("main.c", main)], &opts).unwrap();
    let setup = exe.symbols.iter().find(|s| s.name == "_setup").unwrap();
    assert!(setup.size > 0 && setup.size < 60);
    assert_eq!(sim.read_dm32(0xb9700).unwrap(), expected[0]);
    assert_eq!(sim.read_dm32(0xb9701).unwrap(), expected[1]);
}

// TRLC-LINKS: REQ-TC-060, REQ-TC-058, REQ-TC-091
#[test]
fn restart_clears_data_sections_in_multiple_blocks() {
    for cpu in ["adsp-21371", "adsp-21469", "adsp-2156x"] {
        for split in [false, true] {
            let mut args = vec![format!("-mcpu={cpu}")];
            if split {
                args.push("-fdata-sections".into());
            }
            let opts = sharc_cc::driver::parse_args(&args).unwrap();
            let src = r#"
volatile int a[3000], b[3000], c[3000];
volatile int marker = 19;
int main(void) {
    int result = a[0] + a[2999] + b[0] + b[2999] + c[0] + c[2999];
    a[0] = 1; a[2999] = 2; b[0] = 3; b[2999] = 4; c[0] = 5; c[2999] = 6;
    return result + marker;
}
"#;
            // The unsplit 21371 BSS cannot fit in a single block; keep that compatibility
            // case small, while split BSS must retain its per-object distribution.
            let src = if !split {
                src.replace("3000", "8").replace("2999", "7")
            } else {
                src.into()
            };
            let asm = sharc_cc::driver::to_asm(&src, "restart.c", &opts).unwrap();
            let obj = sharc_cc::driver::assemble(&asm, "restart.s", &opts).unwrap();
            let exe = sharc_cc::driver::link(vec![("restart.o".into(), obj)], &opts)
                .unwrap()
                .exe;
            let sym = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
            if split && cpu == "adsp-21371" {
                let addresses = [sym("_a"), sym("_b"), sym("_c")];
                assert!(addresses.iter().any(|&a| (0xB8000..0xBA000).contains(&a)));
                assert!(addresses.iter().any(|&a| (0xE0000..0xE1000).contains(&a)));
            }
            let mut sim = simrun::load(&exe).unwrap();
            for pass in 0..2 {
                // Poison every word, not just the endpoints main reads.
                let n = if split { 3000 } else { 8 };
                for name in ["_a", "_b", "_c"] {
                    sim.write_dm32(sym(name), &vec![0x55; n]).unwrap();
                }
                sim.core.pc = sym("_start");
                sim.core.idle = false;
                let mut bus = sharc::NullBus;
                let mut steps = 0;
                while !sim.core.idle && steps < 200_000 {
                    sim.step(&mut bus).unwrap();
                    steps += 1;
                }
                assert!(sim.core.idle, "{cpu} split={split} pass={pass}: timeout");
                assert_eq!(
                    sim.read_dm32(sym("__sharc_exit_code")).unwrap(),
                    19,
                    "{cpu} split={split} pass={pass}"
                );
                for name in ["_a", "_b", "_c"] {
                    for offset in 1..n - 1 {
                        assert_eq!(sim.read_dm32(sym(name) + offset as u32).unwrap(), 0);
                    }
                }
            }
        }
    }
}
