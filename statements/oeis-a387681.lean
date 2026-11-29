import Mathlib

/-!
# Numbers with seven base-exponent balancing representations

Source: https://oeis.org/A387681
Credit: @stoyanov-x

OEIS A387681 lists numbers with exactly seven representations
`s_1^x_1 + ... + s_t^x_t`, where the bases are distinct and greater than one,
and the set of bases equals the set of exponents. The source conjectures that
infinitely many such numbers exist.

A representation is encoded as a finite set of pairs `(s, x)`. Distinctness of
bases is enforced by requiring the projection to bases not to lower the
cardinality.
-/

namespace OMA.S_oeis_a387681

/-- A finite base-exponent balancing representation of `n`. -/
def IsRepresentation (n : ℕ) (R : Finset (ℕ × ℕ)) : Prop :=
  R.Nonempty ∧
    (R.image Prod.fst).card = R.card ∧
    R.image Prod.fst = R.image Prod.snd ∧
    (∀ p ∈ R, 1 < p.1) ∧
    ∑ p ∈ R, p.1 ^ p.2 = n

/-- **OEIS A387681 conjecture.** Infinitely many numbers have exactly seven
balancing representations. -/
theorem main :
    Set.Infinite {n : ℕ |
      {R : Finset (ℕ × ℕ) | IsRepresentation n R}.ncard = 7} := by
  sorry

end OMA.S_oeis_a387681
