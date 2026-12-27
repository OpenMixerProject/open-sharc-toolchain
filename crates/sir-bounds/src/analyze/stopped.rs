// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! What a check that did not finish says of itself: where its steps went and what changed last. A value
//! that changes in pass after pass is what keeps a check from its end.

use super::Analyzer;
use crate::link::c_name;

/// How many functions are named.
const NAMED: usize = 8;

/// The steps of each function, without those of the functions it calls, and the last changes.
#[derive(Debug, Default)]
pub struct Course {
    steps: Vec<u64>,
    /// The function whose arguments grew last, and the one whose result did, each with its pass.
    arguments: Option<(u32, usize)>,
    result: Option<(u32, usize)>,
}

impl Course {
    // TRLC-LINKS: REQ-TC-1610
    pub fn count(&mut self, fi: usize, steps: u64) {
        if self.steps.len() <= fi {
            self.steps.resize(fi + 1, 0);
        }
        self.steps[fi] += steps;
    }

    // TRLC-LINKS: REQ-TC-1610
    pub fn arguments_grew(&mut self, pass: u32, fi: usize) {
        self.arguments = Some((pass, fi));
    }

    // TRLC-LINKS: REQ-TC-1610
    pub fn result_grew(&mut self, pass: u32, fi: usize) {
        self.result = Some((pass, fi));
    }

    // TRLC-LINKS: REQ-TC-1610
    /// The functions with the most steps, the largest first.
    fn largest(&self) -> Vec<(usize, u64)> {
        let mut by: Vec<(usize, u64)> = self.steps.iter().copied().enumerate().collect();
        by.retain(|(_, n)| *n > 0);
        by.sort_by_key(|(fi, n)| (std::cmp::Reverse(*n), *fi));
        by.truncate(NAMED);
        by
    }
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-1610
    /// The notes of a check that reached its limit of steps.
    pub fn stopped(&self) -> Vec<String> {
        let name = |fi: usize| c_name(&self.m.funcs[fi].name);
        let share = |n: u64| 100 * n / self.steps.max(1);
        let most = self.course.largest();
        let most: Vec<String> = most
            .iter()
            .map(|(fi, n)| format!("{} {n} ({} %)", name(*fi), share(*n)))
            .collect();
        let grown = |what: &str, last: Option<(u32, usize)>| {
            last.map(|(pass, fi)| format!("{what} of {} in pass {pass}", name(fi)))
        };
        let memory = self.regions.changed_last.as_ref();
        let memory = memory.map(|(pass, r, words)| {
            format!("{} @{words} in pass {pass}", self.regions.info(*r).name)
        });
        let last = [
            grown("the arguments", self.course.arguments),
            grown("the result", self.course.result),
            memory,
        ];
        let last: Vec<String> = last.into_iter().flatten().collect();
        vec![
            format!("not finished: most steps in {}", most.join(", ")),
            format!("not finished: changed last: {}", last.join("; ")),
        ]
    }
}
