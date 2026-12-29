//! Runs `Bytecode::new` and the walk on arbitrary words: they must never panic,
//! overflow the stack or abort, and what is accepted must be exactly what
//! writing its walk back gives.

#![no_main]

use libfuzzer_sys::fuzz_target;
use sungma_check::{Bytecode, Operands, ReadError, Rewrite};

/// Keeps its own stack, as the nesting is as deep as the input makes it.
fn write_back(rewrite: Rewrite<'_>) -> Result<Vec<u32>, ReadError> {
    let mut words = Vec::new();
    let mut waiting = vec![rewrite];
    while let Some(rewrite) = waiting.pop() {
        match rewrite {
            Rewrite::This => words.push(1),
            Rewrite::Computed(name) => words.extend([2, name.0]),
            Rewrite::FactTo { factset, name } => words.extend([3, factset.0, name.0]),
            Rewrite::Union(operands) => counted(4, operands, &mut words, &mut waiting)?,
            Rewrite::Intersection(operands) => counted(5, operands, &mut words, &mut waiting)?,
            Rewrite::Exclusion(sides) => {
                words.push(6);
                waiting.extend([sides.excluded()?, sides.base()?]);
            }
        }
    }
    Ok(words)
}

fn counted<'a>(
    operator: u32,
    operands: Operands<'a>,
    words: &mut Vec<u32>,
    waiting: &mut Vec<Rewrite<'a>>,
) -> Result<(), ReadError> {
    let mut operands = operands.collect::<Result<Vec<_>, _>>()?;
    words.extend([operator, u32::try_from(operands.len()).expect("a count")]);
    operands.reverse();
    waiting.append(&mut operands);
    Ok(())
}

fuzz_target!(|data: &[u8]| {
    // A byte a word, so that operators and counts are common. Sign extension
    // gives the huge ones.
    let words: Vec<u32> = data
        .iter()
        .map(|byte| i32::from(byte.cast_signed()).cast_unsigned())
        .collect();
    if let Ok(bytecode) = Bytecode::new(words.as_slice()) {
        assert_eq!(bytecode.rewrite().and_then(write_back), Ok(words));
    }
});
