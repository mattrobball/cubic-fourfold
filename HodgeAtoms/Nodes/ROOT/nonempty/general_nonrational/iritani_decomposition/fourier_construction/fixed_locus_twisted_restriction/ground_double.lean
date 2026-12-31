module
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section
open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Pasting a lift of the second comparison through the first gives a
single source comparison compatible with both projections. -/
theorem bigJFixed_ground_double {C : Type*} [Bicategory C] {W V T D X : C}
    (v : W ⟶ V) (k : W ⟶ T) (l m t : T ⟶ D)
    (b c : V ⟶ D) (j : D ⟶ X) (a : V ⟶ X) (r : X ⟶ X)
    (d : l ≅ t) (e : m ≫ j ≅ t ≫ j ≫ r)
    (E : b ≫ j ≅ a ≫ 𝟙 X) (F : c ≫ j ≅ a ≫ r)
    (u : k ≫ t ≅ v ≫ b) (y : k ≫ m ≅ v ≫ c)
    (h : (α_ k m j) ≪≫ (k ◁ᵢ e) ≪≫ (α_ k t (j ≫ r)).symm ≪≫ (u ▷ᵢ (j ≫ r)) =
      (y ▷ᵢ j) ≪≫ (α_ v c j) ≪≫
        (v ◁ᵢ (F ≪≫ ((E ≪≫ ρ_ a) ▷ᵢ r).symm ≪≫ (α_ b j r))) ≪≫ (α_ v b (j ≫ r)).symm) :
    let x := (α_ k t j).symm ≪≫ (u ▷ᵢ j) ≪≫ (α_ v b j) ≪≫ (v ◁ᵢ (E ≪≫ ρ_ a))
    ((α_ k l j) ≪≫ (k ◁ᵢ ((d ▷ᵢ j) ≪≫ (ρ_ (t ≫ j)).symm)) ≪≫
      (α_ k (t ≫ j) (𝟙 X)).symm ≪≫ (x ▷ᵢ 𝟙 X) =
      (((k ◁ᵢ d) ≪≫ u) ▷ᵢ j) ≪≫ (α_ v b j) ≪≫ (v ◁ᵢ E) ≪≫ (α_ v a (𝟙 X)).symm) ∧
    (α_ k m j) ≪≫ (k ◁ᵢ (e ≪≫ (α_ t j r).symm)) ≪≫ (α_ k (t ≫ j) r).symm ≪≫ (x ▷ᵢ r) =
      (y ▷ᵢ j) ≪≫ (α_ v c j) ≪≫ (v ◁ᵢ F) ≪≫ (α_ v a r).symm := by
  intro x
  constructor
  · apply Iso.ext
    simp only [x,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
    bicategory
  · let z := (α_ v b (j ≫ r)) ≪≫ (v ◁ᵢ ((α_ b j r).symm ≪≫ ((E ≪≫ ρ_ a) ▷ᵢ r))) ≪≫
      (α_ v a r).symm
    calc
      _ = ((α_ k m j) ≪≫ (k ◁ᵢ e) ≪≫ (α_ k t (j ≫ r)).symm ≪≫ (u ▷ᵢ (j ≫ r))) ≪≫ z := by
        apply Iso.ext
        simp only [x,z,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
        bicategory
      _ = _ := by
        rw [h]
        apply Iso.ext
        simp [z]

end HodgeAtoms.Stack
