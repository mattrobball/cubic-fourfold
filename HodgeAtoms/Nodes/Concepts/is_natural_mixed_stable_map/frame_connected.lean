module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.AlgebraicGeometry.Geometrically.Connected

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The general linear group acting on the frames has geometrically connected fibres. -/
theorem generalLinear_geometricallyConnected (K : Type u) [Field K] (n : ℕ) :
    GeometricallyConnected (TauCeti.GeneralLinear.groupScheme K n).X.hom := by
  have : ConnectedSpace (TauCeti.GeneralLinear.groupScheme K n).X.left := by
    rw [TauCeti.GeneralLinear.groupScheme_X_left]
    change ConnectedSpace (PrimeSpectrum (TauCeti.GeneralLinear.coordinateHopfAlgebra K n))
    infer_instance
  let s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (TauCeti.GeneralLinear.groupScheme K n).X := 1
  exact TauCeti.geometricallyConnected_of_section (s := s.left) (Over.w s)

end HodgeAtoms.Stack
