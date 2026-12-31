module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso

public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso.lift.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_precomp

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Precomposing the family and changing the chosen forgetful lift preserves the target map. -/
theorem exists_cubeMap_precomp_lift {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {M₁ M₂ : StackInGroupoids.{0}}
    (Φ₁ : M₁.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (Φ₂ : M₂.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (τ : M₂.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (eΦ : τ ≫ Φ₁ ≅ Φ₂)
    {p₀₁ p₀₂ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {F₁ : (TauCeti.Stack.twoFiberProduct (Φ₁ ≫ sliceExtensionMap p₀₁)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    {F₂ : (TauCeti.Stack.twoFiberProduct (Φ₂ ≫ sliceExtensionMap p₀₂)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    (hF₁ : IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F₁)
    (hF₂ : IsMixedStableMapTargetMap Y n Φ₂ p₀₂ mp₂ F₂) :
    let q := sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    let s := sliceExtensionMap p₀₁
    let pm := Φ₂ ≫ s
    let p₂ := Φ₂ ≫ sliceExtensionMap p₀₂
    let e := (α_ τ Φ₁ s).symm ≪≫ whiskerRightIso eΦ s ≪≫ (ρ_ pm).symm
    let d := (λ_ q) ≪≫ (ρ_ q).symm
    ∃ ep : p₂ ≅ pm, Nonempty (TauCeti.Stack.twoFiberProduct.lift pm q
      (TauCeti.Stack.twoFiberProduct.fst p₂ q) (TauCeti.Stack.twoFiberProduct.snd p₂ q)
      (whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst p₂ q) ep.symm ≪≫
        TauCeti.Stack.twoFiberProduct.iso p₂ q) ≫
      twoFiberProductCubeMap (Φ₁ ≫ s) q pm q τ (𝟙 _) (𝟙 _) e d ≫ F₁ ≅ F₂) := by
  have hF' := isMixedStableMapTargetMap_precomp Y n τ eΦ hF₁
  obtain ⟨epp, ⟨h₀⟩⟩ := isMixedStableMapTargetMap_comp_iso (M := M₂) (hBG := hBG) (hBS := hBS)
    (hCG := hCG) (hCS := hCS) Y n (Iso.refl Φ₂) hF₂ hF'
  rw [twoFibreProductStackEquivOfIsoLeft_def] at h₀
  exact ⟨epp, ⟨h₀⟩⟩

end HodgeAtoms.Stack
