// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The marks of `Lowering::array_marks`: an array inside another object becomes a pointer that
//! says how many words the array has, also after the optimiser.

use cfront::lower::{lower_as, Lowering};
use cfront::{parse, Options};

// TRLC-LINKS: REQ-TC-051
#[test]
fn unsigned_table_progressions_wrap_and_evaluate_the_index_once() {
    let src = "static const unsigned a[] = {5, 2, 0xffffffffu, 0xfffffffcu};
        unsigned f(unsigned i) { unsigned v = a[i++]; return v + 10u*i; }";
    for (s, loads, last) in [
        (src.to_owned(), 0, 36),
        (src.replace("const", "volatile const"), 1, 36),
        (src.replace("0xfffffffcu", "7"), 1, 47),
    ] {
        let tu = parse(&s, "lookup.c", &Options::default()).unwrap();
        let mut m = lower_as(&tu, Lowering::default()).unwrap();
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap();
        let f = m.func("_f").unwrap();
        assert_eq!(
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| i.op == sir::Opcode::Load)
                .count(),
            loads
        );
        for (i, expected) in [(0, 15), (1, 22), (2, 29), (3, last)] {
            assert_eq!(
                sir::Interp::new(&m).call("_f", &[sir::Val::W(i)]).unwrap(),
                Some(sir::Val::W(expected))
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn composed_indices_preserve_row_stride_and_side_effects() {
    let src = "static const unsigned v[] = {13, 25, 9, 41};
        static const unsigned k[2][3] = {{1,0,2},{2,3,0}};
        unsigned f(unsigned row, unsigned col) {
            unsigned y = v[k[row][col++]];
            return y + 100 * col;
        }";
    for (input, loads) in [
        (src.to_owned(), 1),
        (
            src.replace("const unsigned k", "volatile const unsigned k"),
            2,
        ),
    ] {
        let tu = parse(&input, "lookup.c", &Options::default()).unwrap();
        let mut m = lower_as(&tu, Lowering::default()).unwrap();
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap();
        let f = m.func("_f").unwrap();
        assert_eq!(
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| i.op == sir::Opcode::Load)
                .count(),
            loads,
            "{m}"
        );
        for (r, c, y) in [(0, 1, 213), (1, 1, 241), (1, 2, 313)] {
            let result = sir::Interp::new(&m)
                .call("_f", &[sir::Val::W(r), sir::Val::W(c)])
                .unwrap();
            assert_eq!(result, Some(sir::Val::W(y)));
        }
    }
}

const SRC: &str = "static struct { float a[8]; struct { int k, row[3][5]; } in[2]; } s;
static float whole[4];
void use_it(void *);
void f(int i) {
  use_it(s.a);
  use_it(&s.in[i].row);
  use_it(s.in[1].row[i]);
  use_it(whole);
  use_it(\"text\");
}
float g(void) { s.a[3] = 2.0f; return s.a[3]; }
";

fn module(array_marks: bool) -> sir::Module {
    let tu = parse(SRC, "t.c", &Options::default()).expect("parses");
    let how = Lowering {
        array_marks,
        ..Default::default()
    };
    lower_as(&tu, how).expect("lowers")
}

/// The sizes in the marks of `m`, sorted, each once.
fn sizes(m: &sir::Module) -> Vec<u32> {
    let text = m.to_string();
    let mut v: Vec<u32> = text
        .split("bitcast.")
        .skip(1)
        .map(|t| t.split(' ').next().unwrap().parse().unwrap())
        .collect();
    v.sort_unstable();
    v.dedup();
    v
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn array_storage_follows_the_element_qualifier() {
    let tu = parse(
        "const float coeff[2][3] = {{0}}; const float *slots[2]; float *const fixed[2] = {0};",
        "table.c",
        &Options::default(),
    )
    .unwrap();
    let m = lower_as(&tu, Lowering::default()).unwrap();
    let global = |name: &str| m.globals.iter().find(|g| g.name == name).unwrap();
    assert!(global("_coeff").readonly);
    assert_eq!(global("_coeff").init.as_ref().unwrap().len(), 6);
    assert!(!global("_slots").readonly);
    assert!(global("_fixed").readonly);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn an_array_inside_an_object_is_marked_with_its_words() {
    // in[2] has two items of 16 words
    assert_eq!(sizes(&module(true)), [5, 8, 15, 32]);
    assert_eq!(sizes(&module(false)), [0u32; 0]);
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-451
#[test]
fn the_marks_have_a_text_form() {
    let text = module(true).to_string();
    let back = sir::text::parse_module(&text).unwrap();
    assert_eq!(back.to_string(), text);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn the_optimiser_keeps_the_marks_and_sees_through_them() {
    let mut m = module(true);
    sir::opt::optimize(&mut m);
    assert_eq!(sizes(&m), [5, 8, 15, 32]);
    let text = m.to_string();
    let g = text.split("func @").find(|t| t.starts_with("_g(")).unwrap();
    assert!(g.contains("bitcast.8") && !g.contains("load"), "{g}");
}
