module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Modules.FreeSectionsBaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- If each factor identifies the family of decompositions of an element with
a copy of the group, a fibrewise nonempty étale chart gives a smooth surjective
cover by pairs of elements of the chart. -/
theorem exists_smooth_cover_of_two_pullbacks
    {B P M Q : Scheme.{u}} (p : P ⟶ B) [Smooth p] [GeometricallyIrreducible p]
    (a b m : M ⟶ P) (ha : IsPullback a m p p) (hb : IsPullback b m p p)
    (c : Q ⟶ P) [Etale c] (hc : Surjective (c ≫ p)) :
    ∃ (D : Scheme.{u}) (d : D ⟶ M) (x y : D ⟶ Q),
      Smooth (d ≫ m) ∧ Surjective (d ≫ m) ∧ x ≫ c = d ≫ a ∧ y ≫ c = d ≫ b := by
  have hm : Smooth m := MorphismProperty.of_isPullback (P := @Smooth) ha inferInstance
  have hirr : GeometricallyIrreducible m :=
    MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) ha inferInstance
  let r := pullback.snd c a
  let s := pullback.snd c (r ≫ b)
  have hr : Etale r := by unfold r; infer_instance
  have hs : Etale s := by unfold s; infer_instance
  refine ⟨_, s ≫ r, s ≫ pullback.fst c a, pullback.fst c (r ≫ b),
    inferInstance, ⟨?_⟩, ?_, ?_⟩
  · intro t
    let F : Set M := m ⁻¹' {t}
    have hF : IsIrreducible F := m.isIrreducible_preimage m.isOpenMap isIrreducible_singleton
    have hopen := c.isOpenMap.isOpen_range
    obtain ⟨z, hz⟩ := hc.surj (p t)
    have hit (l : M ⟶ P) (hl : IsPullback l m p p) :
        (F ∩ l ⁻¹' Set.range c).Nonempty := by
      obtain ⟨w, hw, ht⟩ := Stacks.AlgebraicGeometry.IsPullback.exists_preimage hl (c z) t hz
      exact ⟨w, ht, z, hw.symm⟩
    obtain ⟨w, hw, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hF.2 _ _
      (hopen.preimage a.continuous) (hopen.preimage b.continuous) (hit a ha) (hit b hb)
    obtain ⟨w₁, _, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := a) x w hx
    have hy' : c y = (r ≫ b) w₁ := hy.trans (congrArg b hw₁.symm)
    obtain ⟨w₂, _, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := r ≫ b) y w₁ hy'
    refine ⟨w₂, ?_⟩
    exact (congrArg (fun v => m (r v)) hw₂).trans ((congrArg m hw₁).trans hw)
  · rw [Category.assoc, pullback.condition, Category.assoc]
  · rw [pullback.condition, Category.assoc]

end HodgeAtoms
