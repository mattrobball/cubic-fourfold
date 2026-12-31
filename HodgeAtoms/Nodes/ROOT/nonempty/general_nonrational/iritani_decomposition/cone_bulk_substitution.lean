module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace HodgeAtoms

/-- An `R`-algebra map `σ : T → T'` over a commutative semiring is a cone-bulk substitution
with the prescribed images if it is continuous and sends `z, a, Q c, b k` to `z', a', Q' c, b' k`
for every `c` and `k`. -/
@[blueprint "cone_bulk_substitution"]
def IsConeBulkSubstitution {R T T' : Type*} [CommSemiring R]
    [Semiring T] [Algebra R T] [TopologicalSpace T]
    [Semiring T'] [Algebra R T'] [TopologicalSpace T'] {C : Type*}
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T) (σ : T →ₐ[R] T')
    (z' a' : T') (Q' : C → T') (b' : {k : ℕ // 0 < k} → T') : Prop :=
  Continuous σ ∧ σ z = z' ∧ σ a = a' ∧ (∀ c, σ (Q c) = Q' c) ∧ ∀ k, σ (b k) = b' k


end HodgeAtoms
