module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry

/-- A scheme smooth over `Spec ℂ` has regular local rings at every point. -/
theorem HodgeAtoms.isRegularLocalRing_stalk_of_smooth_complex
    {X : Scheme.{0}} {n : ℕ}
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    [SmoothOfRelativeDimension n f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have := SmoothOfRelativeDimension.smooth n f
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f x
