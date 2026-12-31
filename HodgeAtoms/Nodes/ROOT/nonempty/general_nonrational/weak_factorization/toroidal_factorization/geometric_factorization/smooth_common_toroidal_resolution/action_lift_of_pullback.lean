module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.eq_of_dense
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Lifting a group action along a morphism compatible with action and projection
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  TopologicalSpace
open scoped MonoidalLeftAction

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let a smooth group scheme `G` over `ℂ` act on `Y`, and let `π₀ : Z ⟶ Y` be a separated morphism
from a reduced scheme that is an isomorphism over a stable open set with dense preimage. If the
pullbacks of `π₀` along the action map and along the projection of `G ⊗ Y` are the same, then `G`
acts on `Z` and `π₀` is equivariant. -/
theorem exists_action_lift_of_isPullback (G : Over 𝐒) [GrpObj G] [Smooth G.hom] {Y Z : Scheme}
    (y : Y ⟶ 𝐒) [ModObj G (Over.mk y)] (π₀ : Z ⟶ Y) [IsSeparated π₀]
    [AlgebraicGeometry.IsReduced Z] (V : Y.Opens) [IsIso (π₀ ∣_ V)]
    (hd0 : Dense ((π₀ ⁻¹ᵁ V : Z.Opens) : Set Z))
    (hstab : (snd G (Over.mk y)).left ⁻¹ᵁ V ≤ (γ[G, Over.mk y]).left ⁻¹ᵁ V)
    {P : Scheme} (t : P ⟶ (G ⊗ Over.mk y).left) {La Lq : P ⟶ Z}
    (hLa : IsPullback La t π₀ (γ[G, Over.mk y]).left)
    (hLq : IsPullback Lq t π₀ (snd G (Over.mk y)).left) :
    ∃ act : ModObj G (Over.mk (π₀ ≫ y)),
      IsModHom G (Over.homMk π₀ rfl : Over.mk (π₀ ≫ y) ⟶ Over.mk y) := by
  set π : Over.mk (π₀ ≫ y) ⟶ Over.mk y := Over.homMk π₀ rfl
  obtain ⟨s, hs⟩ : ∃ s : G ⊙ₗ Over.mk (π₀ ≫ y) ⟶ Over.mk (π₀ ≫ y),
      s ≫ π = G ⊴ₗ π ≫ γ[G, Over.mk y] := by
    let a := (γ[G, Over.mk y]).left
    let q := (snd G (Over.mk y)).left
    have hw : (snd G (Over.mk (π₀ ≫ y))).left ≫ π₀ =
        (G ◁ π).left ≫ q := by
      change _ = ((G ◁ π) ≫ snd G (Over.mk y)).left
      simp [π]
    let sl := hLq.lift (snd G (Over.mk (π₀ ≫ y))).left (G ◁ π).left hw ≫ La
    have hsl : sl ≫ π₀ = (G ◁ π).left ≫ a := by
      have h1 : sl ≫ π₀ = hLq.lift (snd G (Over.mk (π₀ ≫ y))).left (G ◁ π).left hw ≫ t ≫ a := by
        rw [Category.assoc, hLa.w]
      rw [h1, IsPullback.lift_snd_assoc]
    refine ⟨Over.homMk sl ?_, ?_⟩
    · change sl ≫ π₀ ≫ y = _
      rw [← Category.assoc, hsl, Category.assoc]
      have e3 : a ≫ y = (G ⊗ Over.mk y).hom := Over.w (γ[G, Over.mk y])
      rw [e3]
      exact Over.w (G ◁ π)
    · apply Over.OverMorphism.ext
      simpa [π] using hsl
  have h1 : η[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s =
      (λₗ (Over.mk (π₀ ≫ y))).hom := by
    have hc : (η[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s) ≫ π =
        (λₗ (Over.mk (π₀ ≫ y))).hom ≫ π := by
      have h0 := ModObj.one_smul (M := G) (Over.mk y)
      rw [Category.assoc, hs]
      simp only [MonoidalCategory.selfLeftAction_actionHomLeft,
        MonoidalCategory.selfLeftAction_actionUnitIso] at h0
      simp
      rw [← whisker_exchange_assoc, h0, leftUnitor_naturality]
    apply Over.OverMorphism.ext
    have : AlgebraicGeometry.IsReduced (𝟙_ (Over 𝐒) ⊙ₗ Over.mk (π₀ ≫ y)).left := by
      have : AlgebraicGeometry.IsReduced (Over.mk (π₀ ≫ y)).left := ‹AlgebraicGeometry.IsReduced Z›
      have : IsIso (λₗ[Over 𝐒] (Over.mk (π₀ ≫ y))).hom.left := inferInstance
      exact (λₗ[Over 𝐒] (Over.mk (π₀ ≫ y))).hom.left.isReduced_of_smooth
    refine eq_of_comp_eq_of_dense π₀ V _ _ congr(($hc).left) ?_
    have hc' : (η[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s).left ≫ π₀ =
        (λₗ[Over 𝐒] (Over.mk (π₀ ≫ y))).hom.left ≫ π₀ := by
      simpa [π] using congr(($hc).left)
    rw [hc', Scheme.Hom.comp_preimage]
    exact hd0.preimage (λₗ[Over 𝐒] (Over.mk (π₀ ≫ y))).hom.left.isOpenEmbedding.isOpenMap
  have h2 : μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s =
      (αₗ G G (Over.mk (π₀ ≫ y))).hom ≫ G ⊴ₗ s ≫ s := by
    have hc : (μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s) ≫ π =
        ((αₗ G G (Over.mk (π₀ ≫ y))).hom ≫ G ⊴ₗ s ≫ s) ≫ π := by
      have h0 := ModObj.mul_smul (M := G) (Over.mk y)
      simp only [Category.assoc, hs]
      simp only [MonoidalCategory.selfLeftAction_actionHomLeft,
        MonoidalCategory.selfLeftAction_actionHomRight,
        MonoidalCategory.selfLeftAction_actionAssocIso] at h0
      simp
      rw [← whisker_exchange_assoc, h0, ← MonoidalCategory.whiskerLeft_comp_assoc, hs]
      simp
    apply Over.OverMorphism.ext
    have : AlgebraicGeometry.IsReduced ((G ⊗ G) ⊙ₗ Over.mk (π₀ ≫ y)).left := by
      have : Smooth (G ⊗ G).hom := by
        simp only [Over.tensorObj_hom]
        infer_instance
      have : AlgebraicGeometry.IsReduced (Over.mk (π₀ ≫ y)).left := ‹AlgebraicGeometry.IsReduced Z›
      have : Smooth (Limits.pullback.snd (G ⊗ G).hom (Over.mk (π₀ ≫ y)).hom) :=
        inferInstance
      exact (Limits.pullback.snd (G ⊗ G).hom
        (Over.mk (π₀ ≫ y)).hom).isReduced_of_smooth
    refine eq_of_comp_eq_of_dense π₀ V _ _ congr(($hc).left) ?_
    have e1 : (μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s) ≫ π =
        (μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ G ⊴ₗ π) ≫ γ[G, Over.mk y] := by
      rw [Category.assoc, hs, Category.assoc]
    have e2 : (μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ G ⊴ₗ π) ≫
        CartesianMonoidalCategory.snd G (Over.mk y) =
        CartesianMonoidalCategory.snd (G ⊗ G) (Over.mk (π₀ ≫ y)) ≫ π := by
      simp
    have : Smooth (CartesianMonoidalCategory.snd (G ⊗ G)
        (Over.mk (π₀ ≫ y))).left := by
      have : Smooth (G ⊗ G).hom := by
        simp only [Over.tensorObj_hom]
        infer_instance
      rw [Over.snd_left]
      infer_instance
    refine Dense.mono ?_ (hd0.preimage (CartesianMonoidalCategory.snd (G ⊗ G)
      (Over.mk (π₀ ≫ y))).left.isOpenMap)
    intro x hx
    have h3 : ((μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ G ⊴ₗ π) ≫
        CartesianMonoidalCategory.snd G (Over.mk y)).left x ∈ V := by
      rw [e2]
      exact hx
    have h4 := hstab (x := (μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ G ⊴ₗ π).left x) h3
    change ((μ[G] ⊵ₗ Over.mk (π₀ ≫ y) ≫ s) ≫ π).left x ∈ V
    rw [e1]
    exact h4
  let act : ModObj G (Over.mk (π₀ ≫ y)) := ⟨s, h1, h2⟩
  exact ⟨act, ⟨hs⟩⟩

end HodgeAtoms
