module
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section
open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Compare the two pastings after an étale change of source, with the specified
comparison between their maps to the top chart. -/
theorem bigJFixed_ground_paste {C : Type*} [Bicategory C] {W V T D B X Y : C}
    (v : W ⟶ V) (p : V ⟶ T) (u : T ⟶ D) (m : W ⟶ T)
    (k : W ⟶ B) (l : B ⟶ D) (r : W ⟶ D)
    (a : V ⟶ Y) (b : T ⟶ X) (j : D ⟶ X) (z : B ⟶ Y) (τ : Y ⟶ X)
    (P : p ≫ b ≅ a ≫ τ) (U : u ≫ j ≅ b ≫ 𝟙 X) (A : l ≫ j ≅ z ≫ τ)
    (x : k ≫ z ≅ v ≫ a) (y : k ≫ l ≅ v ≫ p ≫ u)
    (d : m ≅ v ≫ p) (s : r ≅ m ≫ u) (t : r ≅ k ≫ l)
    (hs : (s ≪≫ (d ▷ᵢ u) ≪≫ (α_ v p u)) = t ≪≫ y)
    (h : (α_ k l j) ≪≫ (k ◁ᵢ A) ≪≫ (α_ k z τ).symm ≪≫ (x ▷ᵢ τ) =
      (y ▷ᵢ j) ≪≫ (α_ v (p ≫ u) j) ≪≫
      (v ◁ᵢ ((α_ p u j) ≪≫ (p ◁ᵢ (U ≪≫ (ρ_ b))) ≪≫ P)) ≪≫ (α_ v a τ).symm) :
    let R := (d ▷ᵢ b) ≪≫ (α_ v p b) ≪≫ (v ◁ᵢ P) ≪≫ (α_ v a τ).symm
    let L := (s ▷ᵢ j) ≪≫ (α_ m u j) ≪≫ (m ◁ᵢ U) ≪≫ (α_ m b (𝟙 X)).symm ≪≫
      (R ▷ᵢ 𝟙 X) ≪≫ (α_ (v ≫ a) τ (𝟙 X))
    let N := (t ▷ᵢ j) ≪≫ (α_ k l j) ≪≫ (k ◁ᵢ A) ≪≫ (α_ k z τ).symm ≪≫
      ((x ≪≫ (ρ_ (v ≫ a)).symm) ▷ᵢ τ) ≪≫ (α_ (v ≫ a) (𝟙 Y) τ)
    L = N ≪≫ ((v ≫ a) ◁ᵢ ((λ_ τ) ≪≫ (ρ_ τ).symm)) := by
  intro R L N
  let c := (α_ v (p ≫ u) j) ≪≫ (v ◁ᵢ ((α_ p u j) ≪≫ (p ◁ᵢ (U ≪≫ (ρ_ b))) ≪≫ P)) ≪≫
    (α_ v a τ).symm ≪≫ ((v ≫ a) ◁ᵢ (ρ_ τ).symm)
  calc
    L = (s ▷ᵢ j) ≪≫ (α_ m u j) ≪≫ ((m ◁ᵢ U) ≪≫ (d ▷ᵢ (b ≫ 𝟙 X))) ≪≫
      (α_ (v ≫ p) b (𝟙 X)).symm ≪≫ (((α_ v p b) ≪≫ (v ◁ᵢ P) ≪≫
      (α_ v a τ).symm) ▷ᵢ 𝟙 X) ≪≫ (α_ (v ≫ a) τ (𝟙 X)) := by
      apply Iso.ext
      simp only [L,R,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
      bicategory
    _ = ((s ≪≫ (d ▷ᵢ u) ≪≫ (α_ v p u)) ▷ᵢ j) ≪≫ c := by
      apply Iso.ext
      simp only [c,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
      rw [Bicategory.whisker_exchange d.hom U.hom]
      bicategory
    _ = (t ▷ᵢ j) ≪≫ ((y ▷ᵢ j) ≪≫ (α_ v (p ≫ u) j) ≪≫
        (v ◁ᵢ ((α_ p u j) ≪≫ (p ◁ᵢ (U ≪≫ (ρ_ b))) ≪≫ P)) ≪≫ (α_ v a τ).symm) ≪≫
        ((v ≫ a) ◁ᵢ (ρ_ τ).symm) := by
      rw [hs]
      apply Iso.ext
      simp only [c,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
      bicategory
    _ = _ := by
      rw [← h]
      apply Iso.ext
      simp only [N,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
      bicategory

end HodgeAtoms.Stack
