module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

-- Finding the sheafification instances behind `F.IsCoherent` over `Proj` takes longer than the
-- default limit.
set_option synthInstance.maxHeartbeats 200000 in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite"]
theorem projective_space_coherent_cohomology_finite
    (k : Type u) [Field k] (n : ℕ)
    (F : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Modules)
    (hF : SheafOfModules.IsCoherent F) (j : ℕ) :
    letI : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over
        (Spec (.of k)) := ⟨
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))))⟩
    FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) := by
  have h := (projective_space_coherent_cohomology_finite_child1 k n).2.2 F hF j
  -- The child states finiteness for the structure map `Proj.toSpecCoeff`; here it is unfolded.
  have key : ∀ g : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (.of k),
      g = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) →
      @FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) _ _
        (@Scheme.Modules.cohomologyBaseModule k _ _ ⟨g⟩ F j) := by
    rintro g rfl
    exact h
  exact key _ (Proj.toSpecCoeff_def _).symm


end HodgeAtoms
