module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

/-- An additive homomorphism applied to a finitely supported finite sum reindexes
along an equivalence of index types when the terms match pointwise. -/
@[blueprint "map_finsum_equiv"]
theorem map_finsum_equiv {α β M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (σ : α ≃ β) (G : M →+ N) {u : α → M} {v : β → N}
    (hfin : Function.HasFiniteSupport u)
    (hpt : ∀ w : α, G (u w) = v (σ w)) :
    G (∑ᶠ w, u w) = ∑ᶠ w', v w' := by
  rw [AddMonoidHom.map_finsum G hfin]
  exact (finsum_congr hpt).trans (finsum_comp_equiv σ (f := v))

end HodgeAtoms
