module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic

public section

namespace HodgeAtoms

/-- The homogeneous coefficients of the ordinary chamber scalar algebra, over an arbitrary
semiring `R`. The lattice `L` with allowed subset `allowed` and lattice degree `degree`, the
bulk indices `J` with bulk degrees `bulk`, and the weight `w` are the indexing data. A family
`c` assigns to each `l : L` and each bulk exponent `m : J →₀ ℕ` a polynomial in `z` with
coefficients in `R`. The family is a weight-`w` scalar when its support lies in `allowed`,
odd bulk variables occur with exponent at most 1, and every nonzero `z`-coefficient has total
degree `w`, where `z` has degree 2. The case `R = ℂ` is the scalar used in the geometric
applications. -/
@[blueprint "fourier_chamber_scalar_weight"]
def FourierChamberScalarWeight {L J : Type} {R : Type*} [Semiring R] (allowed : Set L)
    (degree : L → ℤ) (bulk : J → ℤ) (w : ℤ) (c : L → (J →₀ ℕ) → Polynomial R) : Prop :=
  (∀ l m, l ∉ allowed ∨ (∃ j, Odd (bulk j) ∧ 1 < m j) → c l m = 0) ∧
  ∀ l m k, (c l m).coeff k ≠ 0 →
    degree l + m.sum (fun a e => (e : ℤ) * bulk a) + 2 * (k : ℤ) = w

end HodgeAtoms
