module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

import HodgeConjecture.Definitions.AlgebraicGeometry.ClosedImmersion.SourceOpen
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Find a smooth open piece of a divisor over which the resolution is an isomorphism. -/
@[blueprint "divisor_resolution_test_neighborhood"]
theorem divisor_resolution_test_neighborhood
    (k : ℕ) (X V Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension (k + 1) X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension k Y.hom]
    (i : V ⟶ X) [IsClosedImmersion i.left]
    (r : Y ⟶ V) [IsProjective r.left]
    (hr : Scheme.BirationalOver r.left (𝟙 V.left)) :
    ∃ (U Z : Over (Spec ↧ℂ)) (j : U ⟶ X) (q : Z ⟶ U) (a : Z ⟶ V) (b : Z ⟶ Y),
      IsOpenImmersion j.left ∧ IsClosedImmersion q.left ∧ IsOpenImmersion a.left ∧
      IsOpenImmersion b.left ∧ SmoothOfRelativeDimension (k + 1) U.hom ∧
      SmoothOfRelativeDimension k Z.hom ∧ Nonempty (ComplexPoint Z) ∧
      q ≫ j = a ≫ i ∧ b ≫ r = a ∧
      (∀ x : ComplexPoint U,
        Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q)) := by
  obtain ⟨e, he⟩ := hr
  let W := closedImmersionSourceOpenTarget i.left e.target
  let U : Over (Spec ↧ℂ) := Over.mk (W.ι ≫ X.hom)
  let Z : Over (Spec ↧ℂ) := Over.mk (e.target.ι ≫ V.hom)
  let j : U ⟶ X := Over.homMk W.ι rfl
  let a : Z ⟶ V := Over.homMk e.target.ι rfl
  let q : Z ⟶ U := Over.homMk (closedImmersionSourceOpenLift i.left e.target) (by
    change closedImmersionSourceOpenLift i.left e.target ≫ W.ι ≫ X.hom =
      e.target.ι ≫ V.hom
    rw [← Category.assoc, closedImmersionSourceOpenLift_ι, Category.assoc, Over.w i])
  have hbcomp : (e.iso.inv ≫ e.source.ι) ≫ r.left = e.target.ι := by
    have he' : e.iso.hom ≫ e.target.ι = e.source.ι ≫ r.left := by
      simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using he
    rw [Category.assoc, ← he', ← Category.assoc, e.iso.inv_hom_id, Category.id_comp]
  let b : Z ⟶ Y := Over.homMk (e.iso.inv ≫ e.source.ι) (by
    change (e.iso.inv ≫ e.source.ι) ≫ Y.hom = e.target.ι ≫ V.hom
    rw [← Over.w r, ← Category.assoc, hbcomp])
  haveI : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion (e.iso.inv ≫ e.source.ι))
  haveI : IsClosedImmersion q.left :=
    inferInstanceAs (IsClosedImmersion (closedImmersionSourceOpenLift i.left e.target))
  have hU : SmoothOfRelativeDimension (k + 1) U.hom := by
    change SmoothOfRelativeDimension (k + 1) (W.ι ≫ X.hom)
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + (k + 1)) (W.ι ≫ X.hom))
  haveI hZ : SmoothOfRelativeDimension k Z.hom := by
    rw [← Over.w b]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + k) (b.left ≫ Y.hom))
  haveI : Nonempty Z.left := by
    obtain ⟨v, hv⟩ := e.dense_target.nonempty
    exact ⟨⟨v, hv⟩⟩
  haveI : AlgebraicGeometry.IsIntegral Z.left := isIntegral_of_isOpenImmersion e.target.ι
  haveI : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := k) (f := Z.hom)
  refine ⟨U, Z, j, q, a, b, inferInstanceAs (IsOpenImmersion W.ι), inferInstance,
    inferInstanceAs (IsOpenImmersion e.target.ι), inferInstance, hU, hZ, inferInstance,
    Over.OverMorphism.ext (closedImmersionSourceOpenLift_ι i.left e.target),
    Over.OverMorphism.ext hbcomp, ?_⟩
  intro x
  rw [ComplexPoint.range_map_of_closedImmersion i, ComplexPoint.range_map_of_closedImmersion q]
  change (Point.map j x).underlying ∈ Set.range i.left ↔
    x.underlying ∈ Set.range (closedImmersionSourceOpenLift i.left e.target)
  rw [Point.underlying_map, range_closedImmersionSourceOpenLift]
  rfl

end HodgeAtoms
