module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_retract
public import Mathlib.CategoryTheory.Monoidal.Preadditive

public section

open CategoryTheory MonoidalCategory
namespace HodgeAtoms.Stack

/-- A change of trace line leaves the fixed coefficient projection intact.
In particular the same retraction intertwines the obstruction arrows and
the translated action. -/
theorem bigJFixed_central_projection {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalPreadditive C]
    (R : C ⥤ D) [R.Additive]
    {A B H K J : C} (p : A ⟶ B) (s : B ⟶ A) (hs : s ≫ p = 𝟙 B)
    (t : A ⟶ A) (hp : t ≫ p = p) (hi : s ≫ t = s)
    (ht : IsIso (t - 𝟙 A + p ≫ s))
    {X Y Z : D} (e : X ≅ R.obj (A ⊗ K)) (f : Y ≅ R.obj (B ⊗ K))
    (u : X ⟶ X) (y : X ⟶ R.obj (A ⊗ H))
    (hu : u ≫ y = y ≫ R.map (t ▷ H))
    (l : H ⟶ J) (b : J ⟶ K)
    (he : e.hom = y ≫ R.map (A ◁ l) ≫ R.map (A ◁ b))
    (α : X ⟶ Z) (ψ : Y ⟶ Z)
    (hα : α = e.hom ≫ R.map (p ▷ K) ≫ f.inv ≫ ψ) :
    ∃ L : Retract Y X, L.r = e.hom ≫ R.map (p ▷ K) ≫ f.inv ∧
      α = L.r ≫ ψ ∧ L.i ≫ (u - 𝟙 X) = 0 ∧ (u - 𝟙 X) ≫ L.r = 0 ∧
      IsIso (u - 𝟙 X + L.r ≫ L.i) := by
  have h : u ≫ e.hom = e.hom ≫ R.map (t ▷ K) := by
    rw [he, ← Category.assoc, hu]
    simp only [Category.assoc, ← R.map_comp]
    rw [← Category.assoc (t ▷ H), ← whisker_exchange, Category.assoc, ← whisker_exchange]
  obtain ⟨L,hL,h₁,h₂,h₃⟩ :=
    bigJFixed_trace_retract (tensorRight K ⋙ R) p s hs t hp hi ht e f u h
  refine ⟨L,hL,?_,h₁,h₂,h₃⟩
  rw [hL, Category.assoc, Category.assoc]
  exact hα

end HodgeAtoms.Stack
