module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Hironaka.Scheme.BlowUp.FlatBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.lift_action

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- An action of a flat group on `X` that preserves an ideal sheaf lifts to an action on the blow-up,
and the blow-up morphism is equivariant. -/
@[blueprint "blowup_action"]
theorem exists_modObj_blowUp {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] [Flat G.hom]
    {W : Scheme.{u}} (I : X.left.IdealSheafData) (ρ : W ⟶ X.left) (hρ : IsBlowUp I ρ)
    (hinv : I.comap (γ[G, X]).left = I.comap (snd G X).left) :
    ∃ _act : ModObj G (Over.mk (ρ ≫ X.hom)),
      IsModHom G (Over.homMk ρ rfl : Over.mk (ρ ≫ X.hom) ⟶ X) := by
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_blowUp_action_lift X.hom (ρ ≫ X.hom) G.hom I ρ hρ rfl
    (γ[G, X]) η[G] μ[G]
    (by
      have h : lift (toUnit X ≫ η[G]) (𝟙 X) = (λ_ X).inv ≫ η[G] ▷ X := by
        ext1 <;> simp
      have h1 : η[G] ▷ X ≫ γ[G, X] = (λ_ X).hom := ModObj.one_smul X
      have h' : lift (toUnit X ≫ η[G]) (𝟙 X) ≫ γ[G, X] = 𝟙 X := by
        rw [h, Category.assoc, h1, Iso.inv_hom_id]
      exact h')
    (by
      have h : (G ◁ γ[G, X]) ≫ γ[G, X] = (α_ G G X).inv ≫ (μ[G] ▷ X) ≫ γ[G, X] := by
        have h1 : μ[G] ▷ X ≫ γ[G, X] = (α_ G G X).hom ≫ (G ◁ γ[G, X]) ≫ γ[G, X] :=
          ModObj.mul_smul X
        rw [h1, Iso.inv_hom_id_assoc]
      exact h)
    hinv
  let W' : Over S := Over.mk (ρ ≫ X.hom)
  let σ' : G ⊗ W' ⟶ W' := σ
  have h2' : lift (toUnit W' ≫ η[G]) (𝟙 W') ≫ σ' = 𝟙 W' := h2
  have h3' : (G ◁ σ') ≫ σ' = (α_ G G W').inv ≫ (μ[G] ▷ W') ≫ σ' := h3
  have hone : η[G] ▷ W' ≫ σ' = (λ_ W').hom := by
    have h : (λ_ W').inv ≫ η[G] ▷ W' = lift (toUnit W' ≫ η[G]) (𝟙 W') := by
      ext1 <;> simp
    have h4 : (λ_ W').inv ≫ η[G] ▷ W' ≫ σ' = 𝟙 W' := by
      rw [← Category.assoc, h, h2']
    exact (Iso.inv_comp_eq _).mp h4 |>.trans (Category.comp_id _)
  have hmul : (μ[G] ▷ W') ≫ σ' = (α_ G G W').hom ≫ (G ◁ σ') ≫ σ' := by
    have h4 : (α_ G G W').hom ≫ (G ◁ σ') ≫ σ' = (μ[G] ▷ W') ≫ σ' := by
      rw [h3', Iso.hom_inv_id_assoc]
    exact h4.symm
  let act : ModObj G W' := { smul := σ', one_smul := hone, mul_smul := hmul }
  exact ⟨act, ⟨h1⟩⟩

/-- A flat morphism into the blow-up is equivariant as soon as its composite with the blow-up
morphism is equivariant. -/
theorem isModHom_of_comp_blowUp {S : Scheme.{u}} {G W' W X : Over S} [GrpObj G] [Flat G.hom]
    [ModObj G W'] [ModObj G W] [ModObj G X] (k : W' ⟶ W) (ρ : W ⟶ X) [Flat k.left]
    (I : X.left.IdealSheafData) (hρ : IsBlowUp I ρ.left)
    (hinv : I.comap (γ[G, X]).left = I.comap (snd G X).left)
    [IsModHom G ρ] [IsModHom G (k ≫ ρ)] : IsModHom G k := by
  have hc : (γ[G, W'] ≫ k) ≫ ρ = (G ◁ (k ≫ ρ)) ≫ γ[G, X] := by
    rw [Category.assoc]; exact IsModHom.smul_hom
  have hd : ((G ◁ k) ≫ γ[G, W]) ≫ ρ = (G ◁ (k ≫ ρ)) ≫ γ[G, X] := by
    have h1 : γ[G, W] ≫ ρ = (G ◁ ρ) ≫ γ[G, X] := IsModHom.smul_hom
    rw [Category.assoc, h1, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  have hflat : Flat (snd G W').left := by
    rw [Over.snd_left]
    exact inferInstanceAs (Flat (pullback.snd G.hom W'.hom))
  have hadm : (I.comap ((G ◁ (k ≫ ρ)) ≫ γ[G, X]).left).IsInvertible := by
    have hs : (G ◁ (k ≫ ρ)).left ≫ (snd G X).left = (snd G W').left ≫ k.left ≫ ρ.left := by
      rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left, Over.comp_left]
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, hinv,
      ← Scheme.IdealSheafData.comap_comp, hs, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp]
    exact (hρ.admissible.comap_of_flat k.left).comap_of_flat (snd G W').left
  exact ⟨Over.OverMorphism.ext (hρ.hom_ext _ hadm _ _ (congrArg CommaMorphism.left hc)
    (congrArg CommaMorphism.left hd))⟩

end HodgeAtoms
