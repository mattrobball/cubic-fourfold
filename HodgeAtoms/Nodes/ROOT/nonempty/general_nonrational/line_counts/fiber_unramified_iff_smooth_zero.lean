module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Defs
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.BaseChangeLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceGeometry

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- The whole fiber of a locally finitely presented morphism `π` over a complex point
`t : Spec ℂ ⟶ T` lies in the unramified locus of `π` if and only if the scheme fiber
`pullback π t ⟶ Spec ℂ` is smooth of relative dimension zero. No flatness or
properness of `π` is assumed: flatness is only used for the fiber morphism, which
lands in `Spec ℂ`. -/
@[blueprint "fiber_unramified_iff_smooth_zero"]
theorem fiber_unramified_iff_smooth_zero {X T : Scheme} {π : X ⟶ T}
    [LocallyOfFinitePresentation π] (t : Spec (.of ℂ) ⟶ T) :
    (∀ x : (pullback π t : Scheme), Stacks.AlgebraicGeometry.UnramifiedAt π ((pullback.fst π t).base x)) ↔
      SmoothOfRelativeDimension 0 (pullback.snd π t) := by
  have sq : IsPullback (pullback.fst π t) (pullback.snd π t) π t :=
    IsPullback.of_isLimit' ⟨pullback.condition⟩ (pullbackIsPullback π t)
  have hA : (∀ x : (pullback π t : Scheme), Stacks.AlgebraicGeometry.UnramifiedAt π ((pullback.fst π t).base x)) ↔
      ∀ x : (pullback π t : Scheme), Stacks.AlgebraicGeometry.UnramifiedAt (pullback.snd π t) x :=
    forall_congr' fun x => Stacks.AlgebraicGeometry.unramifiedAt_iff_of_isPullback sq x
  have hB : (∀ x : (pullback π t : Scheme), Stacks.AlgebraicGeometry.UnramifiedAt (pullback.snd π t) x) ↔
      Stacks.AlgebraicGeometry.Unramified (pullback.snd π t) :=
    ⟨fun h => ⟨h⟩, fun h x => @Stacks.AlgebraicGeometry.Unramified.unramifiedAt _ _ _ h x⟩
  have hflat : Flat (pullback.snd π t) :=
    Stacks.ProjectiveSpace.flat_of_to_spec_field ℂ _
  have hC : Stacks.AlgebraicGeometry.Unramified (pullback.snd π t) ↔
      SmoothOfRelativeDimension 0 (pullback.snd π t) := by
    rw [← Etale.iff_smoothOfRelativeDimension_zero, Etale.iff_flat_and_formallyUnramified,
      Stacks.AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_formallyUnramified]
    constructor
    · rintro ⟨-, hFU⟩
      exact ⟨hflat, hFU, inferInstance⟩
    · rintro ⟨-, hFU, -⟩
      exact ⟨inferInstance, hFU⟩
  exact hA.trans (hB.trans hC)

end HodgeAtoms
