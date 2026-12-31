module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.DirectSum.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
@[expose] public section
open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms


/-- The nonnegative-degree cycle class is the map selected by descent and naturality. -/
theorem projectiveCycleClass_ofNat
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))] (n : ℕ) :
    projectiveCycleClass X (n : ℤ) = Classical.choose rationalEquivalenceAndProperPushforward X n := by
  rfl





end HodgeAtoms
