module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_whisker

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

/-- Restriction along a lift of the identity cancels the induced transport of the target coefficient on derived sections. -/
theorem bigJFixed_identity_restriction {M U Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (k : StackInGroupoids.Hom U U) (c : Cell(U,M;π,k.vcomp π))
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y;k.vcomp F,G))
    (h : Cell(U,U;k,Id(U))) (hc : c ≪≫ R(h,π) ≪≫ L(π) = Iso.refl _)
    (θ : Cell(U,Y;G,F)) (ht : ε ≪≫ θ = R(h,F) ≪≫ L(F)) (Z : D[Y]) :
    mapRestriction hM hU hU hY π F k c ε Z ≫
      (R*(π,hM,hU)).map ((dmEtaleDerivedTwoMorphism hY hU θ).hom.app Z) = 𝟙 _ := by
  let A := (dmStackDerivedPullback F hY hU).obj Z
  let B := (R*(π,hM,hU)).obj A
  let t := dmEtaleDerivedTwoMorphism hU hU h ≪≫ dmDerivedPullbackIdentityIso U hU
  let y := (adj(π,hM,hU)).counit.app A
  have hπ := dmEtaleDerivedTwoMorphism_trans_app hM hU c (R(h,π) ≪≫ L(π)) B
  rw [hc,dmEtaleDerivedTwoMorphism_refl_app,bigJFixed_identity_whisker hM hU π h B] at hπ
  have hy : mapEvaluation hM hU hU hY π F k c ε Z ≫
      (dmEtaleDerivedTwoMorphism hY hU θ).hom.app Z = y := by
    rw [mapEvaluation_eq]
    simp only [Iso.trans_hom,NatTrans.comp_app,Category.assoc]
    rw [← dmEtaleDerivedTwoMorphism_trans_app,ht,bigJFixed_identity_whisker hY hU F h Z,
      Iso.inv_hom_id_app_assoc]
    have hx := t.hom.naturality y
    erw [hx,← Category.assoc _ _ ((𝟭 _).map y),← Category.assoc,← Category.assoc]
    erw [Category.assoc _ _ (t.hom.app _),← hπ,Category.id_comp]
    rfl
  erw [mapRestriction_eq,← Adjunction.homEquiv_naturality_right,hy]
  exact (adj(π,hM,hU)).right_triangle_components A

end HodgeAtoms.Stack
