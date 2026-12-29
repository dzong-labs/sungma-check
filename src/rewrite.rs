use std::sync::Arc;

use crate::{NameId, ReadError};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Bytecode(Arc<[u32]>);

impl Bytecode {
    pub fn new(words: impl Into<Arc<[u32]>>) -> Result<Self, ReadError> {
        let words = words.into();
        let (what, from) = match past(&words, 1) {
            Ok([]) => return Ok(Self(words)),
            Ok(rest) => ("something is left over", rest),
            Err(fault) => fault,
        };
        let at = words.len().saturating_sub(from.len());
        Err(bad_data(&format!("{what} at word {at}")))
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ReadError> {
        let (words, []) = bytes.as_chunks() else {
            let length = bytes.len();
            return Err(bad_data(&format!(
                "a length in bytes of {length} isn't a multiple of four"
            )));
        };
        let words: Arc<[u32]> = words.iter().copied().map(u32::from_be_bytes).collect();
        Self::new(words)
    }

    #[must_use]
    pub fn words(&self) -> &[u32] {
        &self.0
    }

    pub fn rewrite(&self) -> Result<Rewrite<'_>, ReadError> {
        Rewrite::first(&self.0)
    }

    #[cfg(test)]
    #[cfg(feature = "testkit")]
    pub(crate) fn unchecked(words: &[u32]) -> Self {
        Self(words.into())
    }

    pub(crate) fn operator_at(&self, at: usize) -> Result<(Rewrite<'_>, usize), ReadError> {
        let words = self.0.get(at..).unwrap_or_default();
        let (rewrite, rest) = Rewrite::read(words).map_err(|(what, _)| bad_data(what))?;
        Ok((rewrite, self.0.len().saturating_sub(rest.len())))
    }

    pub(crate) fn move_past(&self, at: &mut usize, rewrites: u32) -> Result<(), ReadError> {
        let words = self.0.get(*at..).unwrap_or_default();
        let rest = skip(words, rewrites.into())?;
        *at = self.0.len().saturating_sub(rest.len());
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub enum Rewrite<'a> {
    This,
    Computed(NameId),
    FactTo { factset: NameId, name: NameId },
    Union(Operands<'a>),
    Intersection(Operands<'a>),
    Exclusion(Exclusion<'a>),
}

impl<'a> Rewrite<'a> {
    fn first(words: &'a [u32]) -> Result<Self, ReadError> {
        let (rewrite, _) = Self::read(words).map_err(|(what, _)| bad_data(what))?;
        Ok(rewrite)
    }

    fn read(words: &'a [u32]) -> Result<(Self, &'a [u32]), Fault<'a>> {
        let (operator, rest) = take(words, "a rewrite is missing")?;
        match operator {
            1 => Ok((Self::This, rest)),
            2 => {
                let (computed, rest) = name(rest)?;
                Ok((Self::Computed(computed), rest))
            }
            3 => {
                let (factset, rest) = name(rest)?;
                let (name, rest) = name(rest)?;
                Ok((Self::FactTo { factset, name }, rest))
            }
            4 => {
                let (operands, rest) = Operands::read(rest)?;
                Ok((Self::Union(operands), rest))
            }
            5 => {
                let (operands, rest) = Operands::read(rest)?;
                Ok((Self::Intersection(operands), rest))
            }
            6 => Ok((Self::Exclusion(Exclusion(rest)), rest)),
            _ => Err(("an unknown operator", words)),
        }
    }

    fn operand_count(&self) -> u64 {
        match self {
            Self::This | Self::Computed(_) | Self::FactTo { .. } => 0,
            Self::Union(operands) | Self::Intersection(operands) => operands.left.into(),
            Self::Exclusion(_) => 2,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Operands<'a> {
    words: &'a [u32],
    left: u32,
    given: bool,
}

impl<'a> Operands<'a> {
    pub(crate) fn remaining(&self) -> u32 {
        self.left
    }

    fn read(words: &'a [u32]) -> Result<(Self, &'a [u32]), Fault<'a>> {
        let (left, rest) = take(words, "a count is missing")?;
        if left == 0 {
            return Err(("a count of zero", words));
        }
        let operands = Self {
            words: rest,
            left,
            given: false,
        };
        Ok((operands, rest))
    }
}

impl<'a> Iterator for Operands<'a> {
    type Item = Result<Rewrite<'a>, ReadError>;

    fn next(&mut self) -> Option<Self::Item> {
        self.left = self.left.checked_sub(1)?;
        if self.given {
            match skip(self.words, 1) {
                Ok(rest) => self.words = rest,
                Err(error) => return Some(Err(error)),
            }
        }
        self.given = true;
        Some(Rewrite::first(self.words))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Exclusion<'a>(&'a [u32]);

impl<'a> Exclusion<'a> {
    pub fn base(self) -> Result<Rewrite<'a>, ReadError> {
        Rewrite::first(self.0)
    }

    pub fn excluded(self) -> Result<Rewrite<'a>, ReadError> {
        Rewrite::first(skip(self.0, 1)?)
    }
}

type Fault<'a> = (&'static str, &'a [u32]);

fn bad_data(what: &str) -> ReadError {
    ReadError::BadData(format!("bytecode: {what}"))
}

fn take<'a>(words: &'a [u32], missing: &'static str) -> Result<(u32, &'a [u32]), Fault<'a>> {
    let (&word, rest) = words.split_first().ok_or((missing, words))?;
    Ok((word, rest))
}

fn name(words: &[u32]) -> Result<(NameId, &[u32]), Fault<'_>> {
    let (name, rest) = take(words, "a name is missing")?;
    Ok((NameId(name), rest))
}

fn skip(words: &[u32], rewrites: u64) -> Result<&[u32], ReadError> {
    past(words, rewrites).map_err(|(what, _)| bad_data(what))
}

fn past(words: &[u32], mut wanted: u64) -> Result<&[u32], Fault<'_>> {
    let mut rest = words;
    while wanted > 0 {
        let (rewrite, after) = Rewrite::read(rest)?;
        wanted = (wanted - 1).saturating_add(rewrite.operand_count());
        rest = after;
    }
    Ok(rest)
}

#[cfg(test)]
mod tests {
    use super::{Exclusion, Rewrite};

    #[test]
    fn an_operand_that_cannot_be_read_is_not_left_out() {
        for words in [&[4, 3, 1][..], &[5, 3, 1]] {
            let operands = match Rewrite::first(words) {
                Ok(Rewrite::Union(operands) | Rewrite::Intersection(operands)) => Some(operands),
                _ => None,
            };
            let operands: Vec<_> = operands.into_iter().flatten().collect();
            assert!(matches!(operands[..], [Ok(Rewrite::This), Err(_), Err(_)]));
        }
    }

    #[test]
    fn a_side_of_an_exclusion_that_cannot_be_read() {
        assert!(Exclusion(&[]).base().is_err());
        assert!(Exclusion(&[1]).excluded().is_err());
        assert!(Exclusion(&[7, 1]).excluded().is_err());
    }
}
