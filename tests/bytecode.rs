use proptest::{collection, prelude::*};
use sungma_check::{Bytecode, NameId, Operands, ReadError, Rewrite, testkit::Expr};

type TestResult = Result<(), ReadError>;

fn walk(rewrite: Rewrite<'_>) -> Result<Expr, ReadError> {
    Ok(match rewrite {
        Rewrite::This => Expr::This,
        Rewrite::Computed(name) => Expr::Computed(name),
        Rewrite::FactTo { factset, name } => Expr::FactTo { factset, name },
        Rewrite::Union(operands) => Expr::Union(walk_all(operands)?),
        Rewrite::Intersection(operands) => Expr::Intersection(walk_all(operands)?),
        Rewrite::Exclusion(sides) => Expr::Exclusion(
            Box::new(walk(sides.base()?)?),
            Box::new(walk(sides.excluded()?)?),
        ),
    })
}

fn walk_all(operands: Operands<'_>) -> Result<Vec<Expr>, ReadError> {
    operands.map(|operand| walk(operand?)).collect()
}

fn refused(words: &[u32], why: &str) {
    assert_eq!(
        Bytecode::new(words),
        Err(ReadError::BadData(format!("bytecode: {why}")))
    );
}

fn computed(name: u32) -> Expr {
    Expr::Computed(NameId(name))
}

#[test]
fn the_document_example() -> TestResult {
    let words = [6, 4, 2, 1, 2, 5, 2, 9];
    let this_or_editor = Expr::Union(vec![Expr::This, computed(5)]);
    let expected = Expr::Exclusion(Box::new(this_or_editor), Box::new(computed(9)));
    assert_eq!(expected.words(), words);
    assert_eq!(walk(Bytecode::new(words)?.rewrite()?)?, expected);
    Ok(())
}

fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().copied().flat_map(u32::to_be_bytes).collect()
}

#[test]
fn the_document_examples_from_their_bytes() -> TestResult {
    let examples: [(&[u32], &[u8]); 4] = [
        (&[1], b"\0\0\0\x01"),
        (
            &[4, 2, 1, 2, 5],
            b"\0\0\0\x04\0\0\0\x02\0\0\0\x01\0\0\0\x02\0\0\0\x05",
        ),
        (
            &[6, 4, 2, 1, 2, 5, 2, 9],
            b"\0\0\0\x06\0\0\0\x04\0\0\0\x02\0\0\0\x01\0\0\0\x02\0\0\0\x05\0\0\0\x02\0\0\0\x09",
        ),
        (
            &[4, 2, 1, 3, 3, 4],
            b"\0\0\0\x04\0\0\0\x02\0\0\0\x01\0\0\0\x03\0\0\0\x03\0\0\0\x04",
        ),
    ];
    for (words, bytes) in examples {
        assert_eq!(Bytecode::from_bytes(bytes)?.words(), words);
    }
    Ok(())
}

#[test]
fn a_name_that_uses_all_four_bytes() -> TestResult {
    let bytecode = Bytecode::from_bytes(&[0, 0, 0, 2, 0x12, 0x34, 0x56, 0x78])?;
    assert_eq!(bytecode.words(), [2, 0x1234_5678]);
    Ok(())
}

#[test]
fn bytes_that_are_not_whole_words() {
    for length in [1, 2, 3, 5, 6, 7] {
        let why = format!("bytecode: a length in bytes of {length} isn't a multiple of four");
        let read = Bytecode::from_bytes(&vec![0; length]);
        assert_eq!(read, Err(ReadError::BadData(why)));
    }
}

#[test]
fn every_operator_and_any_name() -> TestResult {
    let fact_to = Expr::FactTo {
        factset: NameId(0),
        name: NameId(u32::MAX),
    };
    let expected = Expr::Intersection(vec![fact_to, Expr::Union(vec![Expr::This])]);
    let words = [5, 2, 3, 0, u32::MAX, 4, 1, 1];
    assert_eq!(expected.words(), words);
    assert_eq!(walk(Bytecode::new(words)?.rewrite()?)?, expected);
    Ok(())
}

#[test]
fn rre8_bytecode_cut_short() {
    refused(&[4, 3, 1, 2, 5], "a rewrite is missing at word 5");
}

#[test]
fn rre9_bytecode_with_something_left_over() {
    refused(&[1, 2, 5], "something is left over at word 1");
}

#[test]
fn empty_bytecode() {
    refused(&[], "a rewrite is missing at word 0");
}

#[test]
fn an_unknown_operator() {
    refused(&[0], "an unknown operator at word 0");
    refused(&[7], "an unknown operator at word 0");
    refused(&[4, 2, 1, u32::MAX], "an unknown operator at word 3");
}

#[test]
fn a_missing_name() {
    refused(&[2], "a name is missing at word 1");
    refused(&[3], "a name is missing at word 1");
    refused(&[3, 6], "a name is missing at word 2");
}

#[test]
fn a_count_that_is_missing_or_zero() {
    for operator in [4, 5] {
        refused(&[operator], "a count is missing at word 1");
        refused(&[operator, 0], "a count of zero at word 1");
        refused(&[6, 1, operator, 0, 1], "a count of zero at word 3");
    }
}

#[test]
fn too_few_operands() {
    refused(&[4, 2, 1], "a rewrite is missing at word 3");
    refused(&[5, 2, 1], "a rewrite is missing at word 3");
    refused(&[6], "a rewrite is missing at word 1");
    refused(&[6, 1], "a rewrite is missing at word 2");
}

#[test]
fn a_huge_count() {
    refused(&[4, u32::MAX], "a rewrite is missing at word 2");
    refused(&[5, u32::MAX, 1], "a rewrite is missing at word 3");
    refused(&[4, u32::MAX, 4, 2], "a rewrite is missing at word 4");
    let nested = [4, u32::MAX].repeat(100_000);
    refused(&nested, "a rewrite is missing at word 200000");
}

const DEEP: usize = 1_000_000;

#[test]
fn deep_nesting_cut_short() {
    refused(&vec![6; DEEP], "a rewrite is missing at word 1000000");
}

#[test]
fn deep_nesting_of_unions() -> TestResult {
    let mut words = [4, 1].repeat(DEEP);
    words.push(1);
    let bytecode = Bytecode::new(words)?;
    let mut rewrite = bytecode.rewrite()?;
    let mut depth = 0;
    while let Rewrite::Union(mut operands) = rewrite {
        let missing = || Err(ReadError::BadData("no operand".into()));
        rewrite = operands.next().unwrap_or_else(missing)?;
        depth += 1;
    }
    assert!(matches!(rewrite, Rewrite::This));
    assert_eq!(depth, DEEP);
    Ok(())
}

#[test]
fn a_deep_operand_is_scanned_past() -> TestResult {
    let mut words = vec![4, 2];
    words.extend(vec![6; DEEP]);
    words.extend(vec![1; DEEP + 1]);
    words.extend([2, 9]);
    let bytecode = Bytecode::new(words)?;
    let operands = match bytecode.rewrite()? {
        Rewrite::Union(operands) => Some(operands),
        _ => None,
    };
    let last = operands.into_iter().flatten().last();
    assert!(matches!(last, Some(Ok(Rewrite::Computed(NameId(9))))));
    Ok(())
}

fn exprs() -> impl Strategy<Value = Expr> {
    let name = any::<u32>().prop_map(NameId);
    let leaf = prop_oneof![
        Just(Expr::This),
        name.clone().prop_map(Expr::Computed),
        (name.clone(), name).prop_map(|(factset, name)| Expr::FactTo { factset, name }),
    ];
    leaf.prop_recursive(6, 64, 4, |inner| {
        prop_oneof![
            collection::vec(inner.clone(), 1..5).prop_map(Expr::Union),
            collection::vec(inner.clone(), 1..5).prop_map(Expr::Intersection),
            (inner.clone(), inner)
                .prop_map(|(base, excluded)| Expr::Exclusion(Box::new(base), Box::new(excluded))),
        ]
    })
}

fn word() -> impl Strategy<Value = u32> {
    prop_oneof![8 => 0..8_u32, 1 => any::<u32>()]
}

fn word_lists() -> impl Strategy<Value = Vec<u32>> {
    let any_words = collection::vec(word(), 0..16);
    let edited = (exprs(), any::<prop::sample::Index>(), word(), 0..3).prop_map(
        |(expr, index, word, edit)| {
            let mut words = expr.words();
            let at = index.index(words.len());
            match edit {
                0 => words.splice(at..=at, [word]).for_each(drop),
                1 => words.insert(at, word),
                _ => words.truncate(at),
            }
            words
        },
    );
    prop_oneof![any_words, edited]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn every_rewrite_is_read_back(expr in exprs()) {
        let bytecode = Bytecode::new(expr.words())?;
        prop_assert_eq!(walk(bytecode.rewrite()?)?, expr);
    }

    #[test]
    fn nothing_outside_the_grammar_is_taken(words in word_lists()) {
        let read = Bytecode::new(words.as_slice());
        prop_assert_eq!(&Bytecode::from_bytes(&bytes(&words)), &read);
        match read {
            Ok(bytecode) => {
                prop_assert_eq!(walk(bytecode.rewrite()?)?.words(), words);
            }
            Err(error) => prop_assert!(matches!(error, ReadError::BadData(_))),
        }
    }
}
