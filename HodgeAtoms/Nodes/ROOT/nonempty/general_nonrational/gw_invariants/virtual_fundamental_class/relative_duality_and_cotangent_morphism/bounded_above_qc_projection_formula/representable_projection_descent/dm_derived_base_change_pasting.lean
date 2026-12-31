module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_mate_pasting

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The mate for the outer square agrees with the composite of the mates
for the successive base changes, under their fibre-product comparison. -/
@[blueprint "dm_derived_base_change_pasting"]
theorem dmDerivedBaseChange_pasting
    {X S T U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (h : StackInGroupoids.Hom U T)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U) :
    dmDerivedBaseChangePastingTarget f g h hX hS hT hU := by
  let hGeom := twoFibreProduct_baseChange_coherence.{u, u + 1, u, u + 1}
    (C := Scheme) (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)
    (H := T.toSchPseudofunctor) (J := U.toSchPseudofunctor) f g h
  exact dmDerivedBaseChangePastingMatePasting f g h hX hS hT hU hGeom

end HodgeAtoms.Stack
