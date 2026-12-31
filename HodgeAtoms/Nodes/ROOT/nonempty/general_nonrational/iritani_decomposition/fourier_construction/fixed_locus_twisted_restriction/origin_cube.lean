module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Compute one side of the specialization cube by naturality of the
marked comparison and of the closed immersion square. -/
theorem bigJFixed_origin_route {R L N C Y Q : Type*}
    [Category R] [Category L] [Category N] [Category C] [Category Y] [Category Q]
    [Quiver.IsThin Y]
    (a : R ⥤ L) (n : L ⥤ N) (i : N ⥤ C) (y : L ⥤ Y) (v : Y ⥤ C) (t : R ⥤ Q)
    (z : Q ⥤ N) (e : n ⋙ i ⟶ y ⋙ v) (ζ : a ⋙ n ⟶ t ⋙ z)
    {l : L} {x x' : R} {k k' X : Y}
    (d : l ⟶ a.obj x) (j : x ⟶ x') (u : z.obj (t.obj x') ⟶ n.obj (a.obj x'))
    (hu : ζ.app x' ≫ u = 𝟙 _) (r : y.obj (a.obj x') ⟶ X)
    (b : y.obj l ⟶ k) (s : k ⟶ k') (w : k' ⟶ X) :
    i.map (n.map d ≫ ζ.app x) ≫ i.map (z.map (t.map j)) ≫
      i.map u ≫ e.app (a.obj x') ≫ v.map r =
    (e.app l ≫ v.map b) ≫ v.map s ≫ v.map w := by
  have h : n.map (a.map j) ≫ ζ.app x' = ζ.app x ≫ z.map (t.map j) := ζ.naturality j
  have h' : i.map (n.map (d ≫ a.map j)) ≫ e.app (a.obj x') =
      e.app l ≫ v.map (y.map (d ≫ a.map j)) := e.naturality _
  have he : y.map (d ≫ a.map j) ≫ r = b ≫ s ≫ w := Subsingleton.elim _ _
  have hj : (n.map d ≫ ζ.app x) ≫ z.map (t.map j) ≫ u = n.map (d ≫ a.map j) := by
    erw [Category.assoc, ← Category.assoc (ζ.app x),← h,Category.assoc,hu,Category.comp_id,n.map_comp]
  rw [← Category.assoc (i.map (z.map _)), ← i.map_comp, ← Category.assoc,← i.map_comp,
    hj,← Category.assoc,h',Category.assoc,← v.map_comp,he,v.map_comp,v.map_comp,Category.assoc]

/-- The comparison on the common origin and the marked descent cell
give the same specialization, by faithfulness of the closed immersion. -/
theorem bigJFixed_origin_cube {N C Q : Type*} [Category N] [Category C] [Category Q]
    (i : N ⥤ C) [i.Faithful] (z : Q ⥤ N)
    {l₁ l₂ : N} {x₁ x₂ x₁' x₂' : Q} {y₁ y₂ k₁ k₂ X₁ X₂ : C}
    (A : l₁ ⟶ l₂) (B : x₁ ⟶ x₂) (D₁ : l₁ ⟶ z.obj x₁) (D₂ : l₂ ⟶ z.obj x₂)
    (j₁ : x₁ ⟶ x₁') (j₂ : x₂ ⟶ x₂') (α : x₁' ⟶ x₂') (hj : B ≫ j₂ = j₁ ≫ α)
    (p₁ : i.obj (z.obj x₁') ⟶ X₁) (p₂ : i.obj (z.obj x₂') ⟶ X₂)
    (η : X₁ ⟶ X₂) (hp : i.map (z.map α) ≫ p₂ = p₁ ≫ η)
    (e₁ : i.obj l₁ ⟶ y₁) (e₂ : i.obj l₂ ⟶ y₂) (γ : y₁ ⟶ y₂)
    (he : i.map A ≫ e₂ = e₁ ≫ γ)
    (s₁ : y₁ ⟶ k₁) (s₂ : y₂ ⟶ k₂) (γ' : k₁ ⟶ k₂) (hs : γ ≫ s₂ = s₁ ≫ γ')
    (w₁ : k₁ ⟶ X₁) (w₂ : k₂ ⟶ X₂) (hw : γ' ≫ w₂ = w₁ ≫ η)
    (h₁ : i.map D₁ ≫ i.map (z.map j₁) ≫ p₁ = e₁ ≫ s₁ ≫ w₁)
    (h₂ : i.map D₂ ≫ i.map (z.map j₂) ≫ p₂ = e₂ ≫ s₂ ≫ w₂)
    [Mono (i.map (z.map j₂) ≫ p₂)] :
    D₁ ≫ z.map B = A ≫ D₂ := by
  apply i.map_injective
  apply (cancel_mono (i.map (z.map j₂) ≫ p₂)).mp
  rw [i.map_comp,i.map_comp,Category.assoc,Category.assoc (i.map A),h₂,
    ← Category.assoc (i.map A),he,Category.assoc,← Category.assoc γ,hs,Category.assoc,hw,
    ← Category.assoc (i.map (z.map B)),← i.map_comp,← z.map_comp,hj,z.map_comp,i.map_comp,
    Category.assoc,hp]
  simp only [← Category.assoc]
  simpa only [← Category.assoc] using congrArg (fun a => a ≫ η) h₁
end HodgeAtoms.Stack
