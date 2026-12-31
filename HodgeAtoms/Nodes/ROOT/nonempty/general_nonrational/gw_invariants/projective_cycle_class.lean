module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.DirectSum.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public section
open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms






set_option backward.isDefEq.respectTransparency false in
/-- On total singular (co)homology the pairing is the sum of the degreewise evaluations. -/
noncomputable def totalMixedKroneckerPairing
    (K : Type) [CommRing K] [Algebra ℚ K] (T : TopCat.{0}) :
    (⨁ n : ℕ, ↥(T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)) →ₗ[K]
      ((⨁ n : ℕ, ↥(Homology ℚ T n)) →ₗ[ℚ] K) := by
  classical
  refine DirectSum.toModule K ℕ _ fun n => ?_
  let coordinate := DirectSum.component ℚ ℕ (fun j => ↥(Homology ℚ T j)) n
  exact (LinearMap.lcomp K K coordinate).comp (mixedKroneckerPairing K T n)

end HodgeAtoms
