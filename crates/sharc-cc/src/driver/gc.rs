// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Final-link collection for the compiler's packed `.text`. Node zero represents
//! everything retained unconditionally, including assembly, vectors and data.

use sharc_isa::{decode, Kind, Space, Target};
use sharc_ld::Input;
use sharc_obj::{Bind, Object, Reloc, Section, SymKind, SymSection, Width};
use std::collections::BTreeMap;

struct Text {
    section: SymSection,
    owner: Vec<usize>, // graph node per instruction
}

impl Text {
    // TRLC-LINKS: REQ-TC-1644
    fn node(&self, section: SymSection, offset: i64) -> usize {
        if section == self.section {
            return self.owner.get(offset as usize).copied().unwrap_or(0);
        }
        0
    }

    // TRLC-LINKS: REQ-TC-1644
    fn target(&self, obj: &Object, r: &Reloc) -> usize {
        let sym = &obj.symbols[r.sym];
        self.node(sym.section, i64::from(sym.value) + r.addend)
    }
}

/// Only a complete partition by sized functions is safe to move. Leave mixed
/// assembly, explicitly placed code, VISA and DWARF line programs intact.
// TRLC-LINKS: REQ-TC-1644
fn functions(input: &Input, edges: &mut Vec<Vec<usize>>) -> Option<Text> {
    let obj = &input.obj;
    if input.name.ends_with(".s")
        || input.name.ends_with(".asm")
        || obj.sections.iter().any(|s| s.name.starts_with(".debug"))
    {
        return None;
    }
    let i = obj.sections.iter().position(|s| s.name == ".text")?;
    let sec = &obj.sections[i];
    if !sec.flags.exec || sec.width != Width::W48 || sec.data.is_empty() {
        return None;
    }
    if obj.sections.iter().any(|s| {
        record_size(s).is_some_and(|width| s.data.len() % width != 0)
            || s.relocs.iter().any(|r| r.offset >= s.size)
    }) {
        return None;
    }
    let section = SymSection::Sec(i);
    let mut funcs: Vec<_> = obj
        .symbols
        .iter()
        .filter(|s| s.section == section && s.kind == SymKind::Func)
        .collect();
    funcs.sort_by_key(|s| s.value);
    let mut owner = Vec::new();
    let mut handlers = Vec::new();
    for (n, f) in funcs.iter().enumerate() {
        let end = f.value.checked_add(f.size)? as usize;
        if f.value as usize != owner.len() || f.size == 0 || end > sec.data.len() {
            return None;
        }
        let node = edges.len() + n;
        for pc in owner.len()..end {
            match decode(sec.data[pc], Space::Isa).ok()?.kind {
                Kind::Return { rti: true, .. } => handlers.push(node),
                // Same-section relative branches are already encoded, not relocated.
                Kind::Branch {
                    target: Target::Rel(d),
                    ..
                }
                | Kind::Cjump(Target::Rel(d)) => {
                    if !(owner.len()..end).contains(&pc.wrapping_add_signed(d as isize)) {
                        return None;
                    }
                }
                _ => {}
            }
        }
        owner.resize(end, node);
    }
    if owner.len() != sec.data.len() {
        return None;
    }
    edges.resize_with(edges.len() + funcs.len(), Vec::new);
    edges[0].extend(handlers);
    Some(Text { section, owner })
}

// TRLC-LINKS: REQ-TC-1644
fn record_size(sec: &Section) -> Option<usize> {
    match sec.name.as_str() {
        ".wcet.loops" if !sec.flags.alloc => Some(3),
        ".wcet.guards" if !sec.flags.alloc => Some(4),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1644
pub(super) fn collect(inputs: &mut [Input], lazy: &[Input], entry: Option<&str>) {
    let mut edges = vec![Vec::new()];
    let texts: Vec<_> = inputs
        .iter()
        .map(|i| {
            functions(i, &mut edges).unwrap_or(Text {
                section: SymSection::Abs,
                owner: Vec::new(),
            })
        })
        .collect();
    let mut globals = BTreeMap::new();
    for (input, text) in inputs.iter().zip(&texts) {
        for s in &input.obj.symbols {
            if s.bind != Bind::Local && s.section != SymSection::Undef {
                let node = text.node(s.section, s.value.into());
                // Keep duplicate definitions for the linker's weak/strong rules and errors.
                if let Some(other) = globals.insert(s.name.as_str(), node) {
                    edges[0].extend([other, node]);
                }
            }
        }
    }
    if let Some(&root) = entry.and_then(|e| globals.get(e)) {
        edges[0].push(root);
    } else {
        // The linker falls back to the first output code section in placement order.
        return;
    }
    // A selected library member can call back into the program.
    for s in lazy.iter().flat_map(|i| &i.obj.symbols) {
        if s.section == SymSection::Undef {
            edges[0].extend(globals.get(s.name.as_str()));
        }
    }
    for (input, text) in inputs.iter().zip(&texts) {
        for (i, sec) in input.obj.sections.iter().enumerate() {
            if record_size(sec).is_some() {
                continue;
            }
            for r in &sec.relocs {
                let from = text.node(SymSection::Sec(i), r.offset.into());
                let s = &input.obj.symbols[r.sym];
                if s.section == SymSection::Undef {
                    edges[from].extend(globals.get(s.name.as_str()));
                } else {
                    edges[from].push(text.target(&input.obj, r));
                }
            }
        }
    }
    let mut live = vec![false; edges.len()];
    let mut pending = vec![0];
    while let Some(n) = pending.pop() {
        if !std::mem::replace(&mut live[n], true) {
            pending.extend(&edges[n]);
        }
    }
    for (input, text) in inputs.iter_mut().zip(texts) {
        if text.owner.iter().any(|&n| !live[n]) {
            compact(&mut input.obj, &text, &live);
        }
    }
}

/// Prefix counts map old word boundaries (including one-past-end) to new ones.
// TRLC-LINKS: REQ-TC-1644
fn retain_words(sec: &mut Section, owner: &[usize], live: &[bool]) -> Vec<u32> {
    let mut pos = vec![0u32];
    sec.data.retain(|_| {
        let i = pos.len() - 1;
        let keep = live[owner[i]];
        pos.push(pos[i] + u32::from(keep));
        keep
    });
    sec.size = sec.data.len() as u32;
    sec.relocs.retain_mut(|r| {
        let i = r.offset as usize;
        r.offset = pos[i];
        live[owner[i]]
    });
    pos
}

// TRLC-LINKS: REQ-TC-1644
fn compact(obj: &mut Object, text: &Text, live: &[bool]) {
    let SymSection::Sec(index) = text.section else {
        return;
    };
    let pos = retain_words(&mut obj.sections[index], &text.owner, live);
    // Local addresses usually target the section symbol plus a word addend.
    let moved = |off: i64| pos.get(off as usize).map_or(off, |&v| i64::from(v));
    let mut used = vec![false; obj.symbols.len()];
    for i in 0..obj.sections.len() {
        let sec = &obj.sections[i];
        if let Some(width) = record_size(sec) {
            // The first word identifies the owner; a guard's second address may
            // be the exclusive end of the function.
            let mut owner = vec![0; sec.data.len()];
            for r in &sec.relocs {
                let k = r.offset as usize;
                if k.is_multiple_of(width) {
                    owner[k..k + width].fill(text.target(obj, r));
                }
            }
            retain_words(&mut obj.sections[i], &owner, live);
        }
        for r in &mut obj.sections[i].relocs {
            used[r.sym] = true;
            let s = &obj.symbols[r.sym];
            if s.section == text.section {
                let base = i64::from(s.value);
                r.addend = moved(base + r.addend) - moved(base);
            }
        }
    }
    // Lazy selection reads the undefined symbol table, not the relocation list.
    let mut remap = Vec::new();
    let mut symbols = Vec::new();
    for (i, mut s) in obj.symbols.drain(..).enumerate() {
        remap.push(symbols.len());
        if s.section == SymSection::Undef && !used[i] {
            continue;
        }
        if s.section == text.section && s.kind != SymKind::Section {
            if !live[text.node(s.section, s.value.into())] && !used[i] {
                continue;
            }
            s.value = moved(s.value.into()) as u32;
        }
        symbols.push(s);
    }
    obj.symbols = symbols;
    for r in obj.sections.iter_mut().flat_map(|s| &mut s.relocs) {
        r.sym = remap[r.sym];
    }
}
