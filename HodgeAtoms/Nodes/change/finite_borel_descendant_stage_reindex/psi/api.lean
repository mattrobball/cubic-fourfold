module

public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

/-!
# The cotangent operations of a reindexed stage
-/

public section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- A cotangent operation which vanishes on a reindexed stage vanishes on the original one. -/
theorem FiniteBorelDescendantStage.psi_eq_zero_of_reindex {C C' : Type*} {n a b : ℕ}
    {Y B : TopCat.{0}} (D : FiniteBorelDescendantStage C n a b Y B) (f : C' → C) (c' : C')
    (i : Fin n) (h : ∀ t x, (D.reindex f).psi c' i t x = 0) (t : ℤ)
    (x : rationalChowGroup (D.M (f c')).X t) : D.psi (f c') i t x = 0 :=
  h t x

end HodgeAtoms
