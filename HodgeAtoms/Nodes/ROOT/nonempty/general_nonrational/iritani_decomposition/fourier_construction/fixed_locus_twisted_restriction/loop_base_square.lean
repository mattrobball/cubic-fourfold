module
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Groupoid
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Conjugate a comparison at the origin by the chosen marked leg.
Thinness of the parameter scheme identifies both resulting base paths. -/
theorem bigJFixed_loop_base_square {Y B C M : Type*}
    [Category Y] [Category B] [Quiver.IsThin B] [Category C] [Groupoid M]
    (v : Y ⥤ C) (p : C ⥤ M) (f : Y ⥤ B) (l : B ⥤ M) (χ : v ⋙ p ⟶ f ⋙ l)
    {x z y₁ y₂ : Y} {r₁ r₂ d₁ d₂ : B}
    (i : y₁ ⟶ z) (j : y₂ ⟶ z) (a : f.obj y₁ ⟶ r₁) (b : f.obj y₂ ⟶ r₂)
    (γ : v.obj y₁ ⟶ v.obj y₂) (β : l.obj r₁ ⟶ l.obj r₂)
    (h : χ.app y₁ ≫ l.map a ≫ β = p.map γ ≫ χ.app y₂ ≫ l.map b)
    (η : v.obj z ⟶ v.obj z) (hη : γ ≫ v.map j = v.map i ≫ η)
    (e : x ⟶ z) (e' : z ⟶ x) (he : e' ≫ e = 𝟙 _)
    (c₁ : f.obj x ⟶ d₁) (c₂ : f.obj x ⟶ d₂)
    (w₁ : d₁ ⟶ r₁) (w₂ : d₂ ⟶ r₂)
    (δ : l.obj d₁ ⟶ l.obj d₂) (hd : δ ≫ l.map w₂ = l.map w₁ ≫ β) :
    (χ.app x ≫ l.map c₁) ≫ δ =
      p.map (v.map e ≫ η ≫ v.map e') ≫ χ.app x ≫ l.map c₂ := by
  have hn {y : Y} {d r : B} (t : y ⟶ z) (c : f.obj x ⟶ d) (w : d ⟶ r) (a : f.obj y ⟶ r) :
      p.map (v.map (t ≫ e')) ≫ (χ.app x ≫ l.map c) ≫ l.map w = χ.app y ≫ l.map a := by
    have ht : p.map (v.map (t ≫ e')) ≫ χ.app x = χ.app y ≫ l.map (f.map (t ≫ e')) :=
      χ.naturality _
    rw [Category.assoc,← Category.assoc,ht,Category.assoc,← l.map_comp,← l.map_comp,
      show f.map (t ≫ e') ≫ c ≫ w = a from Subsingleton.elim _ _]
  have H : v.map (i ≫ e') ≫ v.map e ≫ η ≫ v.map e' = γ ≫ v.map (j ≫ e') := by
    rw [← Category.assoc,← v.map_comp,Category.assoc,he,Category.comp_id,
      ← Category.assoc,← hη,v.map_comp,Category.assoc]
  apply (cancel_mono (l.map w₂)).mp
  apply (cancel_epi (p.map (v.map (i ≫ e')))).mp
  rw [Category.assoc,hd,← Category.assoc (χ.app x ≫ _),← Category.assoc,
    hn i c₁ w₁ a,Category.assoc,h,Category.assoc,← Category.assoc (p.map (v.map (i ≫ e'))),
    ← p.map_comp,H,p.map_comp,Category.assoc,← hn j c₂ w₂ b]
end HodgeAtoms.Stack
