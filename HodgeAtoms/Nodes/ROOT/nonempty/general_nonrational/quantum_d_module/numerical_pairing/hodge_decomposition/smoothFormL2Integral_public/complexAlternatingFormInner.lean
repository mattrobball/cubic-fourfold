module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import SymplecticGeometry.Analysis.InnerProductSpace.ComplexAlternatingForm

public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Hermitian Gram product of two complex-valued `k`-forms: the library
`SymplecticGeometry.complexAlternatingFormInner`, conjugate-linear in the first form and
linear in the second. This is the Hermitian sesquilinear complexification of
`TauCeti.alternatingFormInner`; see `complexAlternatingFormInner_eq_sesqComplexification`
in the companion API file for that form. -/
noncomputable def complexAlternatingFormInner (k : ℕ)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) : ℂ :=
  SymplecticGeometry.complexAlternatingFormInner V k α β




end Pointwise

universe u v w




end HodgeAtoms
