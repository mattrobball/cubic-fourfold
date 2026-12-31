module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace HodgeAtoms


/-- The linear substitution of the coordinates `b_k` by a matrix `M` over a semiring `R`,
acting on an additive commutative monoid `T`. At an index `k` in the image of `j`, its value
is the sum of `∑_α M β α • b (j α)` over every `β` with `j β = k`; outside that image it is
`b k`. Thus repeated labels are handled by summing the contributions in their fiber. For the
complex cohomology application of Iritani, `R = ℂ`, `T` is a complex algebra, and the basis
coordinates have distinct labels; when `M` represents `g`, this gives `τ̃ ↦ g τ̃` for
`τ̃ = ∑_β b_(j β) φ_β`. -/
@[blueprint "bulk_linear_substitution"]
def bulkLinearSubstitution {R T : Type*} [Semiring R] [AddCommMonoid T] [Module R T] {L : ℕ}
    (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) R) : {k : ℕ // 0 < k} → T :=
  fun k => if ∃ β, j β = k then
    ∑ β, if j β = k then ∑ α, M β α • b (j α) else 0
    else b k

end HodgeAtoms
