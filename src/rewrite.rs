use std::sync::Arc;

use crate::{NameId, ReadError};

/// A rewrite as 32-bit integers, each operator before its operands, and always
/// well formed (RRG4). The `RelationReader` assume-guarantee document gives the
/// grammar.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Bytecode(Arc<[u32]>);

impl Bytecode {
    /// # Errors
    ///
    /// [`ReadError::BadData`] when the words aren't one rewrite with nothing
    /// left over. It says what is wrong, and at which word, counted from 0.
    pub fn new(words: impl Into<Arc<[u32]>>) -> Result<Self, ReadError> {
        let words = words.into();
        let (what, from) = match past(&words) {
            Ok([]) => return Ok(Self(words)),
            Ok(rest) => ("something is left over", rest),
            Err(fault) => fault,
        };
        let at = words.len().saturating_sub(from.len());
        Err(bad_data(&format!("{what} at word {at}")))
    }

    #[must_use]
    pub fn words(&self) -> &[u32] {
        &self.0
    }

    /// # Errors
    ///
    /// None in practice, here and in the rest of the walk, since `new` has read
    /// every word. An evaluator passes one on as it does a failed read: any set
    /// it took instead, empty included, would let somebody in from one side of
    /// an exclusion or the other.
    pub fn rewrite(&self) -> Result<Rewrite<'_>, ReadError> {
        Rewrite::first(&self.0)
    }
}

/// One operator of a [`Bytecode`], read where it stands. Its operands are read
/// when they are asked for, and no tree is built.
#[derive(Clone, Debug)]
pub enum Rewrite<'a> {
    This,
    /// A name in the relation's own namespace.
    Computed(NameId),
    FactTo {
        /// A name in the relation's own namespace.
        factset: NameId,
        /// A name in the namespace of each resource a fact leads to.
        name: NameId,
    },
    Union(Operands<'a>),
    Intersection(Operands<'a>),
    Exclusion(Exclusion<'a>),
}

impl<'a> Rewrite<'a> {
    fn first(words: &'a [u32]) -> Result<Self, ReadError> {
        let (rewrite, _) = Self::read(words).map_err(|(what, _)| bad_data(what))?;
        Ok(rewrite)
    }

    /// The operator that starts `words`, and the words after it and its names
    /// or count: its first operand, when it has one.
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

/// The operands of a union or an intersection, in order: as many as its count
/// says. Reaching the next one scans past the one before.
#[derive(Clone, Debug)]
pub struct Operands<'a> {
    words: &'a [u32],
    left: u32,
    /// Whether the operand that starts `words` has been given. It is scanned
    /// past only if another is asked for.
    given: bool,
}

impl<'a> Operands<'a> {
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
            match skip(self.words) {
                Ok(rest) => self.words = rest,
                Err(error) => return Some(Err(error)),
            }
        }
        self.given = true;
        Some(Rewrite::first(self.words))
    }
}

/// The two sides of an exclusion: the members of the base that aren't members
/// of the excluded one.
#[derive(Clone, Copy, Debug)]
pub struct Exclusion<'a>(&'a [u32]);

impl<'a> Exclusion<'a> {
    /// # Errors
    ///
    /// As for [`Bytecode::rewrite`].
    pub fn base(self) -> Result<Rewrite<'a>, ReadError> {
        Rewrite::first(self.0)
    }

    /// Scans past the base to reach it.
    ///
    /// # Errors
    ///
    /// As for [`Bytecode::rewrite`].
    pub fn excluded(self) -> Result<Rewrite<'a>, ReadError> {
        Rewrite::first(skip(self.0)?)
    }
}

/// What is wrong, and the words from the one at fault to the end.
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

fn skip(words: &[u32]) -> Result<&[u32], ReadError> {
    past(words).map_err(|(what, _)| bad_data(what))
}

/// The words after the rewrite that starts `words`. It counts the rewrites
/// still wanted instead of calling itself, so nesting costs no stack and a
/// count costs no memory.
fn past(words: &[u32]) -> Result<&[u32], Fault<'_>> {
    let mut wanted = 1_u64;
    let mut rest = words;
    while wanted > 0 {
        let (rewrite, after) = Rewrite::read(rest)?;
        // A saturated count is still right: no list is long enough to bring it
        // back to zero.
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
