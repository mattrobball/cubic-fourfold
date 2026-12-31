module


public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_kernel_type.projective_space_locally_noetherian"]
theorem projective_space_locally_noetherian
    (k : Type u) [Field k] (n : ℕ) :
    IsLocallyNoetherian (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) : Scheme.{u}) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  have hA0 : IsNoetherianRing (A 0) :=
    isNoetherianRing_of_ringEquiv k
      (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).symm
  have hSpec : IsLocallyNoetherian (Spec (.of (A 0))) := isLocallyNoetherian_Spec.mpr hA0
  exact @LocallyOfFiniteType.isLocallyNoetherian _ _ (Proj.toSpecZero A) inferInstance hSpec

end HodgeAtoms
