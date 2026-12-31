module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.DirectSum.Internal
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion_public.totalDegreeNovikovPiece

public noncomputable section

open scoped DirectSum

namespace HodgeAtoms



/-- The direct sum of the energy-completed pieces, graded by the sum of the
coefficient degree and the Novikov monomial degree. -/
@[blueprint "def.total_degree_novikov_completion", expose]
def totalDegreeNovikovCompletion {K R M : Type*} [CommRing K] [Ring R] [Algebra K R]
    [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    (curveDegree : M →+ ℤ) : Type _ :=
  ⨁ d : ℤ, totalDegreeNovikovPiece energy grading curveDegree d

/-- The degreewise completion is a ring under the graded Novikov Cauchy product. -/
@[no_expose] instance totalDegreeNovikovCompletionRing {K R M : Type*} [CommRing K] [Ring R]
    [Algebra K R] [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    [SetLike.GradedMonoid grading] (curveDegree : M →+ ℤ) :
    Ring (totalDegreeNovikovCompletion energy grading curveDegree) :=
  DirectSum.ring (A := fun d => totalDegreeNovikovPiece energy grading curveDegree d)

/-- Interpret a finite sum of homogeneous pieces as a single energy-finite Novikov series. -/
def totalDegreeNovikovToSeries {K R M : Type*} [CommRing K] [Ring R]
    [Algebra K R] [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    [SetLike.GradedMonoid grading] (curveDegree : M →+ ℤ) :
    totalDegreeNovikovCompletion energy grading curveDegree →+*
      TauCeti.NovikovSeries R M energy :=
  DirectSum.coeRingHom (totalDegreeNovikovPiece energy grading curveDegree)

/-- Restrict a homomorphism on energy-finite series to the total-degree completion. -/
def totalDegreeNovikovRestrict {K R M S : Type*} [CommRing K] [Ring R] [Algebra K R]
    [AddCommMonoid M] [Ring S] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    [SetLike.GradedMonoid grading] (curveDegree : M →+ ℤ)
    (f : TauCeti.NovikovSeries R M energy →+* S) :
    totalDegreeNovikovCompletion energy grading curveDegree →+* S :=
  f.comp (totalDegreeNovikovToSeries energy grading curveDegree)

end HodgeAtoms
