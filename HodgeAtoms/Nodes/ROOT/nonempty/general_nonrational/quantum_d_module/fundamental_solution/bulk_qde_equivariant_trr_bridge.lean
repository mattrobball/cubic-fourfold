module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_reduction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Sigma.Interval
import Mathlib.Data.ZMod.Units
import Mathlib.Topology.Instances.ZMod

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

public section

namespace HodgeAtoms

/-- Equivariant bulk-direction coefficient identity on the master space from the equivariant
genus-zero TRR: left superderivative of `M_W` equals the fundamental-solution image of the
equivariant quantum product. -/
@[blueprint "bulk_qde_equivariant_trr_bridge"]
theorem bulkQDEEquivariantTRRBridge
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
      (hbW : ∀ t, ∃ x : (borelCohomology (ModuleCat.of ℂ ℂ)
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
      (hInW : GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I)
        pairing correlator)
      (tW : Fin (L + 1)) (s : {a : ℕ // 0 < a})
      (dW : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
      (mW : {a : ℕ // 0 < a} →₀ ℕ) (jW : ℕ),
      let prodEq : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          ({a : ℕ // 0 < a} →₀ ℕ) →
          BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ :=
        fun dd mm => EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
            (fun u => equivariantBulkClass (masterEquivariantTarget X I) ⇑bW u
              (equivariantBulkDegree degree u)) correlator
            (equivariantBulkDegree degree s)
            (equivariantBulkClass (masterEquivariantTarget X I) ⇑bW s
              (equivariantBulkDegree degree s))
            (bW tW) dd mm
      let pEq : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          ({a : ℕ // 0 < a} →₀ ℕ) → ((Fin (L + 1) × ℕ) →₀ Polynomial ℂ) :=
        fun dd mm => (bW.repr (prodEq dd mm)).mapDomain (fun o : Fin (L + 1) => ((o, 0) : Fin (L + 1) × ℕ))
      (((fourierLeftBulkCoefficient
          (fun k => if equivariantBulkOdd degree k then (1 : ℤ) else 0) s mW : ℤ) : Polynomial ℂ) •
        genusZeroFundamentalSolution pairing
          (equivariantBulkClass (masterEquivariantTarget X I) ⇑bW)
          (equivariantBulkOdd degree) correlator
          (bW tW) (decide (Odd (degree tW))) dW (mW + Finsupp.single s 1) (jW + 1)) =
        fundamentalSolutionTangentCoefficient pairing
          (equivariantBulkClass (masterEquivariantTarget X I) ⇑bW)
          (equivariantBulkOdd degree) correlator bW (fun t : Fin (L + 1) => decide (Odd (degree t)))
          pEq dW mW (-(jW : ℤ)) := by
  classical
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
  intro L degree bW hbW pairing correlator hInW tW s dW mW jW
  let W := masterEquivariantTarget X I
  have hh (u : Fin (L+1)) (k : ℕ) (hk : k ≠ degree u) : bW u k = 0 := by
    obtain ⟨x, hx⟩ := hbW u
    rw [hx]
    exact DirectSum.of_eq_of_ne _ _ _ hk
  refine bulkQDE_of_borel_stages W L degree bW hbW pairing correlator hInW ?_ tW s dW mW jW
  intro bound
  let n := bound + TopologicalSpace.dim W.scheme + 2
  obtain ⟨Y,hY,A,hA,B,cor,ι,res,c,b,h⟩ :=
    geometricBorelStage_models W L bW degree hh pairing correlator hInW n
      (by dsimp [n]; omega) (by dsimp [n]; omega)
  exact ⟨n, by dsimp [n]; omega, Y,hY,
    ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩,
    B,cor,ι,res,c,b,h⟩

end HodgeAtoms
