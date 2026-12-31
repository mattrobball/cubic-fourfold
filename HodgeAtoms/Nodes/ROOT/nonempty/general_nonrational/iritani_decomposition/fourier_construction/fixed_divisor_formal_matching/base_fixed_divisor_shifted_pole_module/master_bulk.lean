module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_equivariant_trr_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.bulk_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_subgroup

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

public section

namespace HodgeAtoms

/-- Apply the equivariant bulk bridge to the restricted positive-pole subgroup. -/
theorem master_base_pole_of_empty_bulk
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ωW : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) :
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : Module (Polynomial ℂ)
      (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint (masterEquivariantTarget X I).over) ℂ)).toRingHom
    letI : Finset.HasAntidiagonal
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) :=
        effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωW
    ∀ (L : ℕ) (degree : Fin (L + 1) → ℕ)
      (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ))
      (_hbW : ∀ t, ∃ x : (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint (masterEquivariantTarget X I).over) (degree t) : Type),
        bW t = DirectSum.of (fun r : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint (masterEquivariantTarget X I).over) r : Type)) (degree t) x)
      (pairing : BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ)
          (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ))
      (correlator : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
        ℕ → List (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) →
          Module.Dual (Polynomial ℂ)
            (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ))
      (_hInW : GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I)
        pairing correlator)
      (F : Type) [TopologicalSpace F],
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    let P (a : ℤ → BorelCohomologyRing F ℂ) :=
      ∃ v, FixedDivisorBorelPartialFractions F D v ∧ BorelLoopExpansionAtInfinity F ℂ v a
    let W := masterEquivariantTarget X I
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    let bulk := equivariantBulkClass W bW
    let odd := equivariantBulkOdd degree
    let bo := fun t => decide (Odd (degree t))
    ∀ (ρ : H →+ BorelCohomologyRing F ℂ),
      (∀ (p : Polynomial ℂ) (x : H), ρ (p • x) = Polynomial.aeval (borelLambda F ℂ) p * ρ x) →
      (∀ d t, P (fun i => ρ (if i ≤ 0 then genusZeroFundamentalSolution pairing bulk odd
        correlator (bW t) (bo t) d 0 (-i).toNat else 0))) →
      ∀ p d m, P (fun i => ρ (fundamentalSolutionTangentCoefficient pairing bulk odd
        correlator bW bo p d m i)) := by
  classical
  let : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  let : Module (Polynomial ℂ)
      (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint (masterEquivariantTarget X I).over) ℂ)).toRingHom
  let : Finset.HasAntidiagonal
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) :=
    effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωW
  intro L degree bW hbW pairing correlator hInW F instF
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro D P W H bulk odd bo ρ hρ hzero p d m
  obtain ⟨S, hS, hs, hi⟩ := base_pole_subgroup F ρ hρ
  apply (hS _).mp
  refine fundamentalSolutionTangentCoefficient_mem_of_bulk_bridge pairing bulk odd
    correlator bW bo S hs hi (fun e t => (hS _).mpr (hzero e t)) ?_ p d m
  intro tW s dW mW
  let prodEq := fun dd mm => EquivariantConnection.productCoefficient pairing
    (equivariantBulkDegree degree) (fun u => bulk u (equivariantBulkDegree degree u))
    correlator (equivariantBulkDegree degree s) (bulk s (equivariantBulkDegree degree s))
    (bW tW) dd mm
  refine ⟨fun dd mm => bW.repr (prodEq dd mm), ?_⟩
  intro r
  exact bulkQDEEquivariantTRRBridge X I g ωW L degree bW hbW pairing correlator hInW
    tW s dW mW r

end HodgeAtoms
