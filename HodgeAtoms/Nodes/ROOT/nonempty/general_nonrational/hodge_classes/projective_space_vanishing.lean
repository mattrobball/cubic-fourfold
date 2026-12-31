module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Algebra.DirectSum.Module
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.standard_projective_space_cohomology_is_zero
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Total complex cohomology of complex projective n-space vanishes outside the
even degrees up to `2 * n`. -/
@[blueprint "projective_space_cohomology_vanishing"]
theorem projectiveSpaceCohomologyVanishing (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    ∀ k : ℕ, (Odd k ∨ 2 * n < k) → ∀ x : HC k, x = 0 := by
  dsimp only
  intro k hk x
  let hYCP := (projectiveSpaceAnalyticPointHomeomorph Y n hY).some
  have hzero := standardProjectiveSpaceCohomologyIsZero (ModuleCat.of ℂ (ULift.{0} ℂ)) (ModuleCat.of ℂ (ULift.{0} ℂ)) n k hk
  have hYCPIso : TopCat.of Y.analyticPoint ≅
      TopCat.of (TauCeti.ComplexProjectiveSpace n) := TopCat.isoOfHomeo hYCP
  have hzero' : CategoryTheory.Limits.IsZero ((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj
      (Opposite.op (TopCat.of Y.analyticPoint))) := hzero.of_iso
    (((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) k).mapIso
      hYCPIso.op).symm)
  haveI : Subsingleton ((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj
      (Opposite.op (TopCat.of Y.analyticPoint))) := ModuleCat.isZero_iff_subsingleton.mp hzero'
  exact Subsingleton.elim _ _

end HodgeAtoms
