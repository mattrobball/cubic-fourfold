module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

/-!
# The structure sheaf of `X_et` as a sheaf of commutative rings

New-layer restatement (all schemes of a universe `u`, no base) of the old
`structureSheafCommRing` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- The sheaf of commutative rings on `X_et` associated by sheafification with the structure
presheaf `(V, v) ↦ Γ(V, O_V)`. -/
@[blueprint "def.stack_layer.users.relative_duality.structure_sheaf_comm_ring"]
def structureSheafCommRing (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) :
    Sheaf (etaleTopology X) CommRingCat.{u + 1} :=
  (presheafToSheaf (etaleTopology X) CommRingCat.{u + 1}).obj (structurePresheaf X)

end HodgeAtoms.Stack
