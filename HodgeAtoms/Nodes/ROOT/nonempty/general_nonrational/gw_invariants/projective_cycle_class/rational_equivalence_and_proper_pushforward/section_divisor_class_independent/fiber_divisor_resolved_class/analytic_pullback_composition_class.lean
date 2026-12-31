module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# Pullback composition of the analytic first Chern class
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step of the analytic pullback Chern class gluing: the integral singular first Chern class of
the analytification of a double pullback of an invertible sheaf equals the integral singular
first Chern class of the analytification of the pullback through the composite morphism. -/
@[blueprint "analytic_pullback_composition_class"]
theorem analyticPullbackCompositionChern
    (A B C : Over (Spec ↧ℂ)) (ga : A ⟶ B) (gb : B ⟶ C) (r : ℕ)
    [SmoothOfRelativeDimension r A.hom]
    [T2Space (ComplexPoint A)] [SecondCountableTopology (ComplexPoint A)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left)
    [(generalAnalyticLineBundle A
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ga.left).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gb.left).obj L))).IsContMDiff
          𝓘(ℂ, Fin r → ℂ) ω]
    [(generalAnalyticLineBundle A
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (ga ≫ gb).left).obj L)).IsContMDiff
        𝓘(ℂ, Fin r → ℂ) ω] :
    integralFirstChernClass r (ComplexPoint A)
      (generalAnalyticLineBundle A
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (ga ≫ gb).left).obj L)).Fiber =
    integralFirstChernClass r (ComplexPoint A)
      (generalAnalyticLineBundle A
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ga.left).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gb.left).obj L))).Fiber := by
  let M : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ga.left).obj
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gb.left).obj L)
  let N : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (ga ≫ gb).left).obj L
  have α : M.obj ≅ N.obj := by
    let e := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp ga.left gb.left).app L
    exact asIso e.hom.hom
  have hClass :
      lineBundleClass r (ComplexPoint A) (generalAnalyticLineBundle A M).Fiber =
        lineBundleClass r (ComplexPoint A) (generalAnalyticLineBundle A N).Fiber :=
    analyticLineBundleClass_eq_of_invertibleSheaf_iso A r M N α
  dsimp only [sheafSingularComparisonWithChernClass, integralFirstChernClass, exponentialChernClass]
  rw [hClass.symm]

end HodgeAtoms
