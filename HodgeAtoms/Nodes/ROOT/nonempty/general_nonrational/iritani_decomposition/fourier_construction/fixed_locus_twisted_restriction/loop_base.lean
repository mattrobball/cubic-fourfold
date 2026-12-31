module
public import Mathlib.CategoryTheory.Functor.Category
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A transition through the inverse loop on the curve yields the direct
loop on the base comparisons. -/
theorem bigJFixed_loop_cancel_base {C B : Type*} [Category C] [Category B]
    (q : C ⥤ B) {x y : C} {z r s : B}
    (m : x ⟶ y) (n : y ⟶ x) (ε : y ⟶ y) (a : q.obj y ⟶ z)
    (η θ : z ⟶ z) (d₁ : z ⟶ r) (d₂ : z ⟶ s) (β : r ⟶ s)
    (P₁ : q.obj x ⟶ r) (P₂ : q.obj x ⟶ s) [Epi a]
    (hm : n ≫ m = 𝟙 _) (hi : η ≫ θ = 𝟙 _) (he : a ≫ θ = q.map ε ≫ a)
    (h₁ : (q.map m ≫ a) ≫ d₁ = P₁) (h₂ : (q.map m ≫ a) ≫ d₂ = P₂)
    (hp : P₁ ≫ β = q.map (m ≫ ε ≫ n) ≫ P₂) :
    η ≫ d₁ ≫ β = d₂ := by
  have hj : a ≫ d₁ ≫ β = a ≫ θ ≫ d₂ := by
    have h := congrArg (fun f => q.map n ≫ f) hp
    simp only [← h₁,← h₂, q.map_comp,Category.assoc] at h
    have hn : q.map n ≫ q.map m = 𝟙 _ := by rw [← q.map_comp,hm,CategoryTheory.Functor.map_id]
    simpa only [reassoc_of% hn, ← reassoc_of% he] using h
  have h := (cancel_epi a).mp hj
  rw [h,← Category.assoc,hi,Category.id_comp]

/-- Cancel the chart lift from the projected comparison, using naturality
of the square of the ambient curve. -/
theorem bigJFixed_loop_project_base {U C B S : Type*}
    [Category U] [Category C] [Category B] [Category S]
    (h : U ⥤ C) (q : C ⥤ B) (π : U ⥤ S) (g : S ⥤ B) (y : h ⋙ q ⟶ π ⋙ g)
    {x z : U} {w : S} {r : B} (b : r ≅ g.obj (π.obj z))
    (m : x ⟶ z) (n : z ⟶ x) (hm : m ≫ n = 𝟙 _) (c : π.obj x ⟶ w) :
    (q.map (h.map m) ≫ y.app z ≫ b.inv) ≫ b.hom ≫ g.map (π.map n ≫ c) =
      y.app x ≫ g.map c := by
  have hy : q.map (h.map m) ≫ y.app z = y.app x ≫ g.map (π.map m) := y.naturality m
  rw [Category.assoc,Category.assoc,b.inv_hom_id_assoc,← Category.assoc,hy,Category.assoc,
    ← g.map_comp,← Category.assoc,← π.map_comp,hm,CategoryTheory.Functor.map_id,Category.id_comp]

end HodgeAtoms.Stack
