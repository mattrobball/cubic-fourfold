module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_core
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_difference
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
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

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
local notation "dtri(" hY "," hM "," hN "," t "," g "," ε ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε

/-- Extend the dual difference triangle along a direct sum on the original stack. -/
theorem bigJFixed_augmented_dual_difference {Q W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hQ : IsDeligneMumford Q) (g : StackInGroupoids.Hom Q W) {E₁ E₂ E M : D[W]} (i : (E₁ ⊞ E₂) ⊞ M ≅ E)
    {Y₀ Y₁ Y₂ V G B : D[Q]} (e₁ : (dmStackDerivedPullback g hW hQ).obj E₁ ≅ complexDual Y₁)
    (e₂ : (dmStackDerivedPullback g hW hQ).obj E₂ ≅ complexDual Y₂) (Θ : G ≅ complexDual Y₀)
    (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂) (w₁ : Y₁ ⟶ V) (w₂ : Y₂ ⟶ V)
    (h : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _)
    {b : B ⟶ complexDual V} (hb : IsIso b) {ω₁ ω₂ : B ⟶ (dmStackDerivedPullback g hW hQ).obj E}
    (h₁ : ω₁ = b ≫ complexDualMap w₁ ≫ e₁.inv ≫
      (dmStackDerivedPullback g hW hQ).map (biprod.inl ≫ biprod.inl ≫ i.hom))
    (h₂ : ω₂ = b ≫ complexDualMap w₂ ≫ e₂.inv ≫
      (dmStackDerivedPullback g hW hQ).map (biprod.inr ≫ biprod.inl ≫ i.hom)) :
    ∃ (z : (dmStackDerivedPullback g hW hQ).obj E ⟶ G ⊞ (dmStackDerivedPullback g hW hQ).obj M) (δ : G ⊞ (dmStackDerivedPullback g hW hQ).obj M ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk (ω₁ - ω₂) z δ ∈ distTriang _ ∧
        ω₂ ≫ z = (b ≫ complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv) ≫ biprod.inl := by
  have hadd := dmStackDerivedPullback_additive g hW hQ
  let L := dmStackDerivedPullback g hW hQ
  let x := b ≫ complexDualMap w₁ ≫ e₁.inv ≫ L.map (biprod.inl ≫ (Iso.refl (E₁ ⊞ E₂)).hom)
  let y := b ≫ complexDualMap w₂ ≫ e₂.inv ≫ L.map (biprod.inr ≫ (Iso.refl (E₁ ⊞ E₂)).hom)
  have hx : ω₁ = x ≫ L.map (biprod.inl ≫ i.hom) := by
    rw [h₁]
    simp only [x,L,Iso.refl_hom,Category.comp_id,Functor.map_comp,Category.assoc]
  have hy : ω₂ = y ≫ L.map (biprod.inl ≫ i.hom) := by
    rw [h₂]
    simp only [y,L,Iso.refl_hom,Category.comp_id,Functor.map_comp,Category.assoc]
  rw [hx,hy]
  exact bigJFixed_augmented_difference L i x y _
    (exists_dual_difference_inr hW hQ g (Iso.refl _) e₁ e₂ Θ r₁ r₂ w₁ w₂ h hb rfl rfl)

end HodgeAtoms.Stack
