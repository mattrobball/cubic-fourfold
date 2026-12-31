module

public meta import HodgeAtoms.Blueprint.Attr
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


/-- Over the identity of the base the pullback comparison is restriction,
even when the map of curves does not define a Cartesian square. -/
theorem bigJFixed_mapBaseChange_restriction {M U P Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M}
    (c : Cell(P,M; ϖ.vcomp (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor),l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P,Y; l.vcomp F,G)) (Z : D[Y]) :
    (dmDerivedPullbackIdentityIso M hM).inv.app _ ≫
      mapBaseChange hM hU hP hY π F l hM (ϖ := ϖ) (g := Pseudofunctor.StrongTrans.id _) c ε Z =
      mapRestriction hM hU hP hY π F l
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) ϖ).symm ≪≫ c) ε Z := by
  rw [mapBaseChange_eq, mapRestriction_eq, ← Adjunction.homEquiv_naturality_left]
  congr 1
  obtain ⟨-, -, hvert, -⟩ := dmEtaleDerivedPullbackCoherence.choose_spec.choose_spec
  let u := Bicategory.rightUnitor (B := SchPseudofunctor.{0}) ϖ
  have hs : dmEtaleDerivedTwoMorphism hM hP u.symm = (dmEtaleDerivedTwoMorphism hM hP u).symm :=
    Iso.ext (NatTrans.ext (funext fun K => dmEtaleDerivedTwoMorphism_symm_hom_app hM hP u K))
  rw [mapEvaluation_eq, mapEvaluation_eq, hvert hM hP u.symm c, hs,
    dmEtaleDerivedPullbackRightUnit hM hP ϖ]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app, Category.assoc,
    Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Category.id_comp]
  rfl
end HodgeAtoms.Stack
