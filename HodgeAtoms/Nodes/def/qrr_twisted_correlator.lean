module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import Mathlib.Algebra.Polynomial.Module.Basic
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.Condensed.Discrete.Characterization
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Henselian
import Mathlib.Topology.Order.LowerUpperTopology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The twisted correlators `⟨a_1 ψ^{b_1}, …, a_n ψ^{b_n}⟩^{tw}_{0,n}` of a smooth connected
projective complex variety `F` and a vector bundle `V = ⨁_α V_α` graded by the finite set `W` of
nonzero integers, with values in `ℂ[λ⁻¹]` (the variable of the polynomial ring is `λ⁻¹`) and
multilinear in `a_1, …, a_n ∈ H^*(F(ℂ), ℂ)`.

The first component is the correlator of a fixed homology class `β`: the sum over `j` of
`λ^{-j} ⟨a_1 × ⋯ × a_n, cl(P^{b,j})⟩`, with the twisted evaluation cycles `P^{b,j}` in
`CH_{D - |b| - j}(F^n)_ℚ`, which are zero for `j > D - |b|`. The second component is the correlator
of a numerical class `d`: the sum over the finitely many homology classes of numerical class `d`
represented by genus-zero stable maps. -/
@[blueprint "def.qrr_twisted_correlator"]
def qrrTwistedCorrelator
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ) (b : Fin n → ℕ) :
    (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over) →
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
        (Polynomial ℂ)) ×
    (effectiveNumericalCurveClasses F.structureMap →
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
        (Polynomial ℂ)) := by
  classical
  let fixedClass
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over)) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
        (Polynomial ℂ) := by
    let D : ℤ := Stack.gwVirtualDimension F n β
    let Fn := schemePower F.over n
    have hFnProps := schemePower_projective_integral F n
    letI : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
    letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
    letI : IsProjective Fn.hom := hFnProps.2.2.1
    letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
    letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
    let TFn : TopCat := TopCat.of (ComplexPoint Fn)
    -- `⟨-, cl(P^{b,j})⟩` as a linear form on `H^*(F^n(ℂ), ℂ)`.
    let pairing (j : ℕ) :=
      (LinearMap.applyₗ' ℂ (projectiveCycleClassTotal Fn (D - ∑ i, (b i : ℤ) - (j : ℤ))
        (qrrTwistedEvaluationCycle F W hW V n β b j))).comp (totalMixedKroneckerPairing ℂ TFn)
    exact (∑ j ∈ Finset.range ((D - ∑ i, (b i : ℤ)).toNat + 1),
      (Polynomial.monomial j).comp (pairing j)).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))
  exact ⟨fixedClass, fun d =>
    ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset, fixedClass β⟩

end HodgeAtoms
