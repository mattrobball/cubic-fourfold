module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.cup_coeff_zero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a smooth real manifold `X`, if closed smooth complex forms `η` and `α` represent an integer
multiple of the complexification of `a` and the complexification of `b` respectively, and
`a ∪ b = 0` in real singular cohomology, then the complex cup product of their de Rham classes
vanishes. -/
theorem cup_deRhamClassMap_eq_zero_of_realCup_eq_zero
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (p q : ℕ) (m : ℤ)
    (a : (TopCat.of X).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) p)
    (b : (TopCat.of X).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) q)
    (hcup : (TopCat.of X).singularCup ℝ
      (MonoidalCategory.leftUnitor (ModuleCat.of ℝ ℝ)).inv
      (MonoidalCategory.leftUnitor (ModuleCat.of ℝ ℝ)).hom
      p q (p + q) rfl a b = 0)
    (η : (closedForms E X).1 p)
    (hclη : deRhamClassMap (E := E) X p η =
      m • (((HomologicalComplex.homologyFunctor _ _ p).mapIso
          (singularCochainULiftIso ℂ (TopCat.of X)).1).hom
        ((singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of X)).1.2 p
          (((HomologicalComplex.homologyFunctor _ _ p).mapIso
            (singularCochainULiftIso ℝ (TopCat.of X)).1).inv a))))
    (α : (closedForms E X).1 q)
    (hclα : deRhamClassMap (E := E) X q α =
      (((HomologicalComplex.homologyFunctor _ _ q).mapIso
          (singularCochainULiftIso ℂ (TopCat.of X)).1).hom
        ((singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of X)).1.2 q
          (((HomologicalComplex.homologyFunctor _ _ q).mapIso
            (singularCochainULiftIso ℝ (TopCat.of X)).1).inv b)))) :
    (TopCat.of X).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl
      (deRhamClassMap (E := E) X p η)
      (deRhamClassMap (E := E) X q α) = 0 := by
  rw [hclη, hclα, map_zsmul, LinearMap.smul_apply]
  rw [singularCup_realToComplex_zero (algebraMap ℝ ℂ) (TopCat.of X) p q a b hcup, smul_zero]

end HodgeAtoms
