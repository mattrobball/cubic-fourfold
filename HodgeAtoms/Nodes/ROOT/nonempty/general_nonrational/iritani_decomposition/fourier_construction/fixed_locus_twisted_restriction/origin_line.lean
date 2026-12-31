module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Groupoid

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- The normalized comparison at the section computes the same map on
the parameter base as the comparison at any other point over it. -/
theorem bigJFixed_origin_normalized {R Y B C M : Type*}
    [Category R] [Category Y] [Groupoid B] [Quiver.IsThin B] [Category C] [Category M]
    (v : Y ⥤ C) (p : C ⥤ M) (f : Y ⥤ B) (l : B ⥤ M) (c : v ⋙ p ⟶ f ⋙ l)
    (b : R ⥤ B) (w : R ⥤ C) (β : b ⋙ l ⟶ w ⋙ p)
    {x x' y y' : Y} {s s' z : R} {r : B}
    (i : y ⟶ x) (i' : y' ⟶ x') (a : f.obj y ⟶ r) (a' : f.obj y' ⟶ r)
    (F : f.obj x ⟶ b.obj s) (F' : f.obj x' ⟶ b.obj s') (q : s' ⟶ z)
    (η : v.obj x' ⟶ w.obj z)
    (hn : (c.app x' ≫ l.map F' ≫ β.app s') ≫ p.map (w.map q) = p.map η) :
    ∃ K : l.obj r ⟶ p.obj (w.obj z),
      (c.app y' ≫ l.map a') ≫ K = p.map (v.map i' ≫ η) ∧
      ∀ j : s ⟶ z, p.map (v.map i) ≫ (c.app x ≫ l.map F ≫ β.app s) ≫ p.map (w.map j) =
        (c.app y ≫ l.map a) ≫ K := by
  let m := inv a' ≫ f.map i' ≫ F' ≫ b.map q
  have h : ∀ {u t : Y} {d : R} (e : u ⟶ t) (a₀ : f.obj u ⟶ r)
      (g : f.obj t ⟶ b.obj d) (j : d ⟶ z),
      p.map (v.map e) ≫ (c.app t ≫ l.map g ≫ β.app d) ≫ p.map (w.map j) =
        (c.app u ≫ l.map a₀) ≫ l.map m ≫ β.app z := by
    intro u t d e a₀ g j
    have he : p.map (v.map e) ≫ c.app t = c.app u ≫ l.map (f.map e) := c.naturality e
    have hj : l.map (b.map j) ≫ β.app z = β.app d ≫ p.map (w.map j) := β.naturality j
    have hm : f.map e ≫ g ≫ b.map j = a₀ ≫ m := Subsingleton.elim _ _
    simp only [Category.assoc,← hj]
    rw [← Category.assoc,he,Category.assoc,← Category.assoc (l.map g),← l.map_comp,
      ← Category.assoc (l.map (f.map e)),← l.map_comp,hm,l.map_comp,Category.assoc]
  refine ⟨l.map m ≫ β.app z,?_,h i a F⟩
  rw [← h i' a' F' q,hn,p.map_comp]

/-- Recover the section comparison from the ambient overlap at the marked point. -/
theorem bigJFixed_origin_section {Y C : Type*} [Groupoid Y] [Groupoid C]
    (v : Y ⥤ C) {x₁ x₂ a₁ a₂ X₁ X₂ y₁ y₂ : Y} {w₁ w₂ z₁ z₂ : C}
    (E₁ : x₁ ⟶ a₁) (E₂ : x₂ ⟶ a₂) (p₁ : a₁ ⟶ X₁) (p₂ : a₂ ⟶ X₂)
    (b₁ : y₁ ⟶ X₁) (b₂ : y₂ ⟶ X₂) (e₁ : v.obj a₁ ⟶ w₁) (e₂ : v.obj a₂ ⟶ w₂)
    (ζ₁ : w₁ ⟶ z₁) (ζ₂ : w₂ ⟶ z₂) (u₁ : z₁ ⟶ w₁) (u₂ : z₂ ⟶ w₂)
    (hu₁ : u₁ ≫ ζ₁ = 𝟙 _) (hu₂ : u₂ ≫ ζ₂ = 𝟙 _)
    (δ : z₁ ⟶ z₂) (η : v.obj X₁ ⟶ v.obj X₂) (γ : v.obj y₁ ⟶ v.obj y₂)
    (h : δ ≫ u₂ ≫ inv e₂ ≫ v.map p₂ = (u₁ ≫ inv e₁ ≫ v.map p₁) ≫ η)
    (hg : γ ≫ v.map b₂ = v.map b₁ ≫ η) :
    (v.map (b₁ ≫ inv p₁ ≫ inv E₁) ≫ v.map E₁ ≫ e₁) ≫ ζ₁ ≫ δ =
      γ ≫ (v.map (b₂ ≫ inv p₂ ≫ inv E₂) ≫ v.map E₂ ≫ e₂) ≫ ζ₂ := by
  have hu₁' := (cancel_mono ζ₁).mp (show u₁ ≫ ζ₁ = inv ζ₁ ≫ ζ₁ by rw [hu₁,IsIso.inv_hom_id])
  have hu₂' := (cancel_mono ζ₂).mp (show u₂ ≫ ζ₂ = inv ζ₂ ≫ ζ₂ by rw [hu₂,IsIso.inv_hom_id])
  subst u₁ u₂
  apply (cancel_mono (inv ζ₂ ≫ inv e₂ ≫ v.map p₂)).mp
  simp only [Functor.map_comp,Functor.map_inv,Category.assoc,h,IsIso.hom_inv_id_assoc,
    IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id,hg]

/-- Cancel the base change at the section and apply the resulting
compatibility to the whole marked curve. -/
theorem bigJFixed_origin_line {C M : Type*} [Groupoid C] [Groupoid M]
    (p : C ⥤ M) {x₁ x₂ y₁ y₂ s₁ s₂ w₁ w₂ z₁ z₂ : C} {r₁ r₂ : M}
    (i₁ : y₁ ⟶ x₁) (i₂ : y₂ ⟶ x₂) (γ : y₁ ⟶ y₂) (γ' : s₁ ⟶ s₂)
    (a₁ : p.obj y₁ ⟶ r₁) (a₂ : p.obj y₂ ⟶ r₂) (b₁ : p.obj s₁ ⟶ r₁) (b₂ : p.obj s₂ ⟶ r₂)
    (β : r₁ ⟶ r₂) (ha : a₁ ≫ β = p.map γ ≫ a₂) (hb : b₁ ≫ β = p.map γ' ≫ b₂)
    (K₁ : r₁ ⟶ p.obj w₁) (K₂ : r₂ ⟶ p.obj w₂)
    (e₁ : s₁ ⟶ w₁) (e₂ : s₂ ⟶ w₂) (he₁ : b₁ ≫ K₁ = p.map e₁) (he₂ : b₂ ≫ K₂ = p.map e₂)
    (ζ₁ : w₁ ⟶ z₁) (ζ₂ : w₂ ⟶ z₂) (δ : z₁ ⟶ z₂)
    (he : e₁ ≫ ζ₁ ≫ δ = γ' ≫ e₂ ≫ ζ₂)
    (F₁ : p.obj x₁ ⟶ p.obj w₁) (F₂ : p.obj x₂ ⟶ p.obj w₂)
    (h₁ : p.map i₁ ≫ F₁ = a₁ ≫ K₁) (h₂ : p.map i₂ ≫ F₂ = a₂ ≫ K₂) :
    F₁ ≫ p.map (ζ₁ ≫ δ) = p.map (inv i₁ ≫ γ ≫ i₂) ≫ F₂ ≫ p.map ζ₂ := by
  have h : K₁ ≫ p.map (ζ₁ ≫ δ) = β ≫ K₂ ≫ p.map ζ₂ := by
    apply (cancel_epi b₁).mp
    rw [← Category.assoc,he₁,← p.map_comp,he,p.map_comp,p.map_comp,← he₂,
      ← Category.assoc b₁,hb,Category.assoc,Category.assoc]
  apply (cancel_epi (p.map i₁)).mp
  rw [← Category.assoc,h₁,Category.assoc,h,← Category.assoc,ha,Category.assoc,
    ← Category.assoc a₂,← h₂,← Category.assoc (p.map i₁),← p.map_comp,
    IsIso.hom_inv_id_assoc,p.map_comp,Category.assoc,Category.assoc]
end HodgeAtoms.Stack
