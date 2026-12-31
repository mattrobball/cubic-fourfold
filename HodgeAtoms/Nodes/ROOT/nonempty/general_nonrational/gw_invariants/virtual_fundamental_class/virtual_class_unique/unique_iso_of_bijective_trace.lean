module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Abstract Yoneda form of the trace-pair comparison: if a functor `R` and two morphisms
`t₁ : R H₁ ⟶ K`, `t₂ : R H₂ ⟶ K` make the maps `f ↦ R f ≫ tᵢ` bijective for every object of the
source category, then there is exactly one isomorphism `b : H₁ ≅ H₂` with `R b ≫ t₂ = t₁`. -/
@[blueprint "HodgeAtoms.Stack.uniqueIsoOfBijectiveTrace"]
theorem uniqueIsoOfBijectiveTrace
    {C : Type*} [Category C] {D : Type*} [Category D] (R : C ⥤ D) {K : D}
    {H₁ H₂ : C} (t₁ : R.obj H₁ ⟶ K) (t₂ : R.obj H₂ ⟶ K)
    (h₁ : ∀ X : C, Function.Bijective (fun f : X ⟶ H₁ => R.map f ≫ t₁))
    (h₂ : ∀ X : C, Function.Bijective (fun f : X ⟶ H₂ => R.map f ≫ t₂)) :
    ∃! b : H₁ ≅ H₂, R.map b.hom ≫ t₂ = t₁ := by
  obtain ⟨b, hb⟩ := (h₂ H₁).2 t₁
  obtain ⟨b', hb'⟩ := (h₁ H₂).2 t₂
  have hbb' : b ≫ b' = 𝟙 H₁ := by
    apply (h₁ H₁).1
    simp only [Functor.map_comp, Functor.map_id, Category.assoc, Category.id_comp, hb', hb]
  have hb'b : b' ≫ b = 𝟙 H₂ := by
    apply (h₂ H₂).1
    simp only [Functor.map_comp, Functor.map_id, Category.assoc, Category.id_comp, hb, hb']
  let e : H₁ ≅ H₂ := ⟨b, b', hbb', hb'b⟩
  refine ⟨e, hb, ?_⟩
  intro c hc
  have hhom : c.hom = b := (h₂ H₁).1 (by
    change R.map c.hom ≫ t₂ = R.map b ≫ t₂
    rw [hc]
    exact hb.symm)
  exact Iso.ext hhom

end HodgeAtoms.Stack

