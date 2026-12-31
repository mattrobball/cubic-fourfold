module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.MarkovCategory.Basic
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A polynomial with the geometric value of a descendant integral is determined by it. -/
private theorem valueUnique (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) (p q : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d v a p)
    (hq : IsGeometricBorelDescendantValue Y n d v a q) : p = q := by
  obtain ⟨⟨s, m, c, h⟩, -⟩ := hp
  exact inj (h.trans (hq.2 s m c).symm)

/-- A finite basis of `H_T^*(Z)` over `ℂ[λ]` containing the unit makes `ℂ[λ] → H_T^*(pt)` injective. -/
theorem lambdaInjective (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (b : let H := BorelCohomologyRing Z ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H
        (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
      ∃ (N : ℕ) (b : Module.Basis (Fin N) (Polynomial ℂ) H) (j : Fin N), b j = 1) :
    Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)) := by
  let : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) := Module.compHom _
        (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
  obtain ⟨N, b, j, hj⟩ := b
  have key : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)) := by
    intro p q hpq
    have hs : p • b j = q • b j := by
      rw [hj]
      change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) p * 1 = Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) q * 1
      rw [hpq]
    have := congrArg (fun x => b.repr x j) hs
    simpa using this
  let f : C(Z, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
  have hf : ∀ (t : ℂˣ) (y : Z), f (t • y) = t • f y := fun _ _ => rfl
  intro p q hpq
  apply key
  have e := congrArg (borelCohomologyRingPullback (R := ℂ) f hf) hpq
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
    borelCohomologyRingPullback_lambda] at e
  exact e
/-- The equivariant Poincaré pairing and the last-mark descendant covectors of a smooth projective
variety with an algebraic torus action are determined by their geometric values. -/
@[blueprint "geometric_borel_fundamental_solution_inputs_unique"]
theorem geometricBorelFundamentalSolutionInputs_unique (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B B' : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (c c' : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B c →
      GeometricBorelFundamentalSolutionInputs Y B' c' → B = B' ∧ c = c' := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨N, b, -, ⟨j, hj⟩, -⟩ := (geometricBorelFundamentalSolutionRealization Y action).1
  have inj := lambdaInjective (ComplexPoint Y.over) ⟨N, b, j, hj⟩
  intro B B' c c' h h'
  constructor
  · apply LinearEquiv.ext; intro x
    apply LinearMap.ext; intro y
    exact valueUnique Y inj _ _ _ _ _ _ (h.1 x y) (h'.1 x y)
  · funext d k xs
    apply LinearMap.ext; intro b
    exact valueUnique Y inj _ _ _ _ _ _ (h.2 d k xs b) (h'.2 d k xs b)

end HodgeAtoms
