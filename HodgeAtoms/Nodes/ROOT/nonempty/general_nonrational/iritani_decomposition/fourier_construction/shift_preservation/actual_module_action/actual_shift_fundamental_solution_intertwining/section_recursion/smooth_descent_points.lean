module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- A morphism `h` from a smooth scheme `V` over `ℂ` descends along a smooth surjective morphism
`q : V ⟶ X` when it takes equal values at complex points with the same image under `q`. -/
@[blueprint "HodgeAtoms.exists_desc_of_smooth_surjective_points"]
theorem exists_desc_of_smooth_surjective_points {V X Z : Over Sℂ} (q : V ⟶ X) [Smooth q.left]
    [Surjective q.left] [Smooth V.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] (h : V ⟶ Z)
    (hh : ∀ a b : ComplexPoint V, Point.map q a = Point.map q b → Point.map h a = Point.map h b) :
    ∃ f : X ⟶ Z, q ≫ f = h := by
  let R : Over Sℂ := Over.mk (pullback.fst q.left q.left ≫ V.hom)
  let a : R ⟶ V := Over.homMk (pullback.fst q.left q.left) rfl
  let b : R ⟶ V := Over.homMk (pullback.snd q.left q.left) (by
    change pullback.snd q.left q.left ≫ V.hom = pullback.fst q.left q.left ≫ V.hom
    rw [← q.w, ← Category.assoc, ← Category.assoc, pullback.condition])
  have : Smooth R.hom := inferInstanceAs (Smooth (pullback.fst q.left q.left ≫ V.hom))
  have hq : a ≫ q = b ≫ q := Over.OverMorphism.ext pullback.condition
  have hab : a ≫ h = b ≫ h := SeidelVarietyHelpers.hom_ext_points _ _ fun p => by
    have h1 := hh (p ≫ a) (p ≫ b) (by
      change (p ≫ a) ≫ q = (p ≫ b) ≫ q
      rw [Category.assoc, Category.assoc, hq])
    exact (Category.assoc _ _ _).symm.trans (Eq.trans h1 (Category.assoc _ _ _))
  have key : pullback.fst q.left q.left ≫ h.left = pullback.snd q.left q.left ≫ h.left :=
    congrArg (fun m : R ⟶ Z => m.left) hab
  have hdesc : ∀ {T : Scheme.{0}} (g₁ g₂ : T ⟶ V.left), g₁ ≫ q.left = g₂ ≫ q.left →
      g₁ ≫ h.left = g₂ ≫ h.left := fun g₁ g₂ hg => by
    have h1 := congrArg (pullback.lift g₁ g₂ hg ≫ ·) key
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using h1
  have hd := EffectiveEpi.fac q.left h.left hdesc
  refine ⟨Over.homMk (EffectiveEpi.desc q.left h.left hdesc) ?_, Over.OverMorphism.ext hd⟩
  rw [← cancel_epi q.left, ← Category.assoc, hd]
  exact h.w.trans q.w.symm

end HodgeAtoms
