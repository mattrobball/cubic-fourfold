module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_core
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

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

/-- In the dual difference triangle the second lift followed by the outgoing arrow is the dual composite through the second branch. -/
theorem exists_dual_difference_inr {Q W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hQ : IsDeligneMumford Q) (g : StackInGroupoids.Hom Q W) {E₁ E₂ E : D[W]} (i : E₁ ⊞ E₂ ≅ E)
    {Y₀ Y₁ Y₂ V G B : D[Q]} (e₁ : (dmStackDerivedPullback g hW hQ).obj E₁ ≅ complexDual Y₁)
    (e₂ : (dmStackDerivedPullback g hW hQ).obj E₂ ≅ complexDual Y₂) (Θ : G ≅ complexDual Y₀)
    (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂) (w₁ : Y₁ ⟶ V) (w₂ : Y₂ ⟶ V)
    (h : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _)
    {b : B ⟶ complexDual V} (hb : IsIso b) {ω₁ ω₂ : B ⟶ (dmStackDerivedPullback g hW hQ).obj E}
    (h₁ : ω₁ = b ≫ complexDualMap w₁ ≫ e₁.inv ≫
      (dmStackDerivedPullback g hW hQ).map (biprod.inl ≫ i.hom))
    (h₂ : ω₂ = b ≫ complexDualMap w₂ ≫ e₂.inv ≫
      (dmStackDerivedPullback g hW hQ).map (biprod.inr ≫ i.hom)) :
    ∃ (z : (dmStackDerivedPullback g hW hQ).obj E ⟶ G) (δ : G ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk (ω₁ - ω₂) z δ ∈ distTriang _ ∧
        ω₂ ≫ z = b ≫ complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv := by
  subst h₁ h₂
  have hadd := dmStackDerivedPullback_additive g hW hQ
  obtain ⟨z, δ, h₂, hz⟩ := exists_difference_triangle_inr (dmStackDerivedPullback g hW hQ) i _ _ _
    (complexDual_split_triangle r₁ r₂ w₁ w₂ h Θ e₁ e₂ (asIso b))
  refine ⟨z, δ, ?_, ?_⟩
  · simpa only [asIso_hom, Category.assoc] using h₂
  · rw [Category.assoc, Category.assoc, Category.assoc, hz, biprod.inr_desc, Iso.inv_hom_id_assoc]

/-- The dual of a triangle `Y₀ ⟶ Y₁ ⊞ Y₂ ⟶ V` on `Q`, when the duals of `Y₁` and `Y₂` are the pullbacks of
the two summands of a complex `E` on `W`. -/
theorem exists_dual_difference {Q W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hQ : IsDeligneMumford Q) (g : StackInGroupoids.Hom Q W) {E₁ E₂ E : D[W]} (i : E₁ ⊞ E₂ ≅ E)
    {Y₀ Y₁ Y₂ V G B : D[Q]} (e₁ : (dmStackDerivedPullback g hW hQ).obj E₁ ≅ complexDual Y₁)
    (e₂ : (dmStackDerivedPullback g hW hQ).obj E₂ ≅ complexDual Y₂) (Θ : G ≅ complexDual Y₀)
    (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂) (w₁ : Y₁ ⟶ V) (w₂ : Y₂ ⟶ V)
    (h : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _)
    {b : B ⟶ complexDual V} (hb : IsIso b) {ω₁ ω₂ : B ⟶ (dmStackDerivedPullback g hW hQ).obj E}
    (h₁ : ω₁ = b ≫ complexDualMap w₁ ≫ e₁.inv ≫
      (dmStackDerivedPullback g hW hQ).map (biprod.inl ≫ i.hom))
    (h₂ : ω₂ = b ≫ complexDualMap w₂ ≫ e₂.inv ≫
      (dmStackDerivedPullback g hW hQ).map (biprod.inr ≫ i.hom)) :
    ∃ (z : (dmStackDerivedPullback g hW hQ).obj E ⟶ G) (δ : G ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk (ω₁ - ω₂) z δ ∈ distTriang _ := by
  obtain ⟨z, δ, hδ, -⟩ := exists_dual_difference_inr hW hQ g i e₁ e₂ Θ r₁ r₂ w₁ w₂ h hb h₁ h₂
  exact ⟨z, δ, hδ⟩

end HodgeAtoms.Stack
