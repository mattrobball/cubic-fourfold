module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.Complex.Basic

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- The projections of a power of a scheme over a field to its factors are flat. -/
theorem powerProjection_flat {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (n : ℕ)
    (r : Fin n) : Flat (WidePullback.π (fun _ : Fin n => f) r) := by
  let o : {j : Fin n // j ≠ r} → (X ⟶ Spec (.of k)) := fun _ => f
  let p : widePullback (Spec (.of k)) (fun _ : Fin n => X) (fun _ => f) ⟶
      widePullback (Spec (.of k)) (fun _ : {j : Fin n // j ≠ r} => X) o :=
    WidePullback.lift (WidePullback.base _) (fun j => WidePullback.π (fun _ : Fin n => f) j.1)
      (fun j => WidePullback.π_arrow _ _)
  have hp (j) : p ≫ WidePullback.π o j = WidePullback.π (fun _ : Fin n => f) j.1 :=
    WidePullback.lift_π _ _ _ _ _
  have sq : IsPullback p (WidePullback.π (fun _ : Fin n => f) r) (WidePullback.base o) f := by
    refine ⟨⟨(WidePullback.lift_base _ _ _ _).trans (WidePullback.π_arrow _ r).symm⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s => WidePullback.lift (s.snd ≫ f)
        (fun j => if h : j = r then s.snd else s.fst ≫ WidePullback.π o ⟨j, h⟩) ?_) ?_ ?_ ?_⟩⟩
    · intro j
      by_cases h : j = r
      · rw [dite_eq_left h]
      · rw [dite_eq_right h, Category.assoc]
        exact (congrArg (s.fst ≫ ·) (WidePullback.π_arrow o ⟨j, h⟩)).trans s.condition
    · intro s
      apply WidePullback.hom_ext
      · intro j
        rw [Category.assoc, hp, WidePullback.lift_π, dite_eq_right j.2]
      · rw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base]
        exact s.condition.symm
    · intro s
      rw [WidePullback.lift_π, dite_eq_left rfl]
    · intro s m h₁ h₂
      apply WidePullback.hom_ext
      · intro j
        rw [WidePullback.lift_π]
        by_cases h : j = r
        · subst h
          rw [dite_eq_left rfl, h₂]
        · rw [dite_eq_right h, ← h₁, Category.assoc, hp]
      · rw [WidePullback.lift_base, ← h₂, Category.assoc, WidePullback.π_arrow]
  have : Flat (WidePullback.base o) := inferInstance
  exact MorphismProperty.of_isPullback sq this

end HodgeAtoms
