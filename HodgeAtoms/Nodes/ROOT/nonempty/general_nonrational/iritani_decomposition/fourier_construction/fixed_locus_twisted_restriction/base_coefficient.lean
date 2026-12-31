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

/-- Base change of relative sections intertwines a coefficient endomorphism with its pullback to the test curve. -/
theorem bigJFixed_base_coefficient {M U P N Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hN : IsDeligneMumford N) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P N} {g : StackInGroupoids.Hom N M}
    (c : Cell(P,M;ϖ.vcomp g,l.vcomp π)) (Z : D[Y])
    (χ : (dmStackDerivedPullback F hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z) :
    let y := mapBaseChange hM hU hP hY π F l hN (ϖ := ϖ) (g := g) c (Iso.refl _) Z
    let t := dmDerivedPullbackCompIso F l hY hU hP
    (dmStackDerivedPullback g hM hN).map ((R*(π,hM,hU)).map χ) ≫ y =
      y ≫ (R*(ϖ,hN,hP)).map (t.hom.app Z ≫ (dmStackDerivedPullback l hU hP).map χ ≫ t.inv.app Z) := by
  intro y t
  unfold y
  erw [mapBaseChange_eq,← Adjunction.homEquiv_naturality_left,← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [mapEvaluation_eq]
  let u := dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP
  let H := dmStackDerivedPullback l hU hP
  let f := (R*(π,hM,hU)).map χ
  have hg := (dmDerivedPullbackCompIso g ϖ hM hN hP).inv.naturality f
  have hn := u.hom.naturality f
  simp only [Functor.comp_map] at hg hn
  have h := (adj(π,hM,hU)).counit.naturality χ
  simp only [Functor.comp_map, Functor.id_map] at h
  erw [← Category.assoc,hg,Category.assoc,← Category.assoc _ (u.hom.app _),hn]
  simp only [dmEtaleDerivedTwoMorphism_refl_app,Category.comp_id,Category.assoc]
  erw [← Category.assoc (H.map _) (H.map _),← H.map_comp,h,H.map_comp]
  erw [Category.assoc (H.map _),Category.assoc _ _ (t.hom.app Z ≫ _),
    Category.assoc _ _ (t.hom.app Z ≫ _),Category.assoc _ _ (t.hom.app Z ≫ _),
    Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
