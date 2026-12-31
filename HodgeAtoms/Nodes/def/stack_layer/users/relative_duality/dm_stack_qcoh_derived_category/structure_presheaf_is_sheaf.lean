module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

/-!
# The structure presheaf of `X_et` is a sheaf
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X`, the presheaf `(V, v) ↦ Γ(V, O_V)` is a sheaf for the
étale topology of `X_et`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf"]
theorem structurePresheaf_isSheaf (X : StackInGroupoids.{u}) :
    Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget
    (J := etaleTopology X.toSchPseudofunctor)
    (P' := structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
    (s := forget RingCat)).2
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  rw [etaleTopology, Precoverage.isSheaf_toGrothendieck_iff]
  intro V W f R hR
  exact structurePresheaf_etaleCoverDescent X.toSchPseudofunctor f R hR

end HodgeAtoms.Stack
