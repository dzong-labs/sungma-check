#![no_main]

use libfuzzer_sys::fuzz_target;
use sungma_check::{Bytecode, Operands, ReadError, Rewrite};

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

fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().copied().flat_map(u32::to_be_bytes).collect()
}

fuzz_target!(|data: &[u8]| {
    if let Ok(bytecode) = Bytecode::from_bytes(data) {
        assert_eq!(bytes(bytecode.words()), data);
    }
    let words: Vec<u32> = data
        .iter()
        .map(|byte| i32::from(byte.cast_signed()).cast_unsigned())
        .collect();
    let read = Bytecode::new(words.as_slice());
    assert_eq!(Bytecode::from_bytes(&bytes(&words)), read);
    if let Ok(bytecode) = read {
        assert_eq!(bytecode.rewrite().and_then(write_back), Ok(words));
    }
});
