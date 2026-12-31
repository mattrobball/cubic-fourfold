module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section

namespace HodgeAtoms

/-- The `j`-fold composite of the degree-two linear maps `E`, starting in degree `p`.
The zeroth iterate is the identity on `M p`. The next iterate postcomposes with
`E (p + 2 * j)`, the map from the degree reached after `j` steps. -/
@[blueprint "graded_raise_iterate"]
def gradedRaiseIterate {K : Type*} [Semiring K] {M : ℕ → Type*} [∀ p, AddCommMonoid (M p)]
    [∀ p, Module K (M p)] (E : ∀ p, M p →ₗ[K] M (p + 2)) :
    (j p : ℕ) → M p →ₗ[K] M (p + 2 * j)
  | 0, _ => LinearMap.id
  | j + 1, p => (E (p + 2 * j)).comp (gradedRaiseIterate E j p)

end HodgeAtoms
