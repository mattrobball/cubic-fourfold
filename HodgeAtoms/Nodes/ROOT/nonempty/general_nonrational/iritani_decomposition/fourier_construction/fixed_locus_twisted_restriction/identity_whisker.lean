module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "Id(" U ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor U)
local notation "L(" f ")" => Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f
local notation "R(" h "," f ")" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h f

/-- Whiskering a comparison to the identity amounts to evaluating its pullback comparison on the pulled object. -/
theorem bigJFixed_identity_whisker {M U : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : StackInGroupoids.Hom U M) {k : StackInGroupoids.Hom U U}
    (h : Cell(U,U;k,Id(U))) (A : D[M]) :
    (dmEtaleDerivedTwoMorphism hM hU (R(h,π) ≪≫ L(π))).hom.app A =
      (dmDerivedPullbackCompIso π k hM hU hU).hom.app A ≫
        (dmEtaleDerivedTwoMorphism hU hU h ≪≫ dmDerivedPullbackIdentityIso U hU).hom.app
          ((dmStackDerivedPullback π hM hU).obj A) := by
  have he := dmDerivedPullbackCompIso_whiskerRight_app hM hU hU π h A
  rw [dmEtaleDerivedTwoMorphism_trans_app,dmEtaleDerivedPullbackLeftUnit]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
  erw [← Category.assoc,he,Category.assoc,Category.comp_id]

end HodgeAtoms.Stack
