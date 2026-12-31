module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantQuantumProductFormula
import all HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantQuantumProductFormula
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaFamily
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaFamily
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.ampleNovikovEnergy
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.homogeneous_family
import HodgeAtoms.Nodes.«def».iritani.effective_curve_energy
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.equivariant_product_coefficient.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Idx // Even (d a)}
local notation "OddIdx[" d "]" => {a : Idx // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- Unfolding of the encoding of a bulk monomial as even exponents and an odd support. -/
theorem equivariantBulkEncode_eq {L : ℕ} (degree : Fin (L + 1) → ℕ) (m : Idx →₀ ℕ) :
    equivariantBulkEncode degree m =
      (m.comapDomain Subtype.val Subtype.val_injective.injOn,
        m.support.subtype fun a => Odd (equivariantBulkDegree degree a)) := by
  rfl

section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- Constant polynomials act by complex scalars on the Borel cohomology ring. -/
theorem polynomial_C_smul_eq (r : ℂ)
    (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    (Polynomial.C r) • x = r • x := by
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  change (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)
    (Polynomial.C r)) * x = r • x
  rw [Polynomial.aeval_C, Algebra.smul_def]

variable (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)

/-- Unfolding of the equivariant quantum product coefficient formula. -/
theorem equivariantQuantumProductFormula_eq
    (basis : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint Y.over) ℂ), ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (correlator : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (x y : ↥(effectiveNumericalCurveClasses Y.structureMap) →
      (Idx →₀ ℕ) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ) :
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator x y d m =
      letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
        effectiveCurveAntidiagonal Y.structureMap ω
      letI : Finset.HasAntidiagonal (Idx →₀ ℕ) := inferInstance
      let odd := equivariantBulkOdd degree
      let bulk := equivariantBulkClass Y φ
      if TauCeti.OddSquarefree (EquivariantConnection.parity odd) m then
        ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ f ∈ Finset.HasAntidiagonal.antidiagonal e.2,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ s ∈ Finset.HasAntidiagonal.antidiagonal p.2, ∑ k ∈ (x e.1 p.1).support,
            (EquivariantConnection.mergeSign odd p.1 p.2 *
                EquivariantConnection.mergeSign odd s.1 s.2 *
                (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
                  (EquivariantConnection.parity odd) s.1 else 0)) •
              EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
                (fun t => bulk t (equivariantBulkDegree degree t))
                correlator
                k (x e.1 p.1 k) (y f.1 s.1) f.2 s.2
      else 0 := by
  rfl

/-- Additivity in the first class of a support sum of product coefficients weighted by a
degree-dependent integer scalar. -/
theorem support_sum_productCoefficient_add
    (pairing : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (bulk : ∀ j : Idx, (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) (equivariantBulkDegree degree j) : Type))
    (correlator : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hcorr_left : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d n ((x + y) :: rest) =
        correlator d n (x :: rest) + correlator d n (y :: rest))
    (w : ℕ → ℤ)
    (h₁ h₂ : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (c : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    (∑ k ∈ (h₁ + h₂).support,
      w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        bulk correlator k ((h₁ + h₂) k) c d m) =
    (∑ k ∈ h₁.support,
      w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        bulk correlator k (h₁ k) c d m) +
    (∑ k ∈ h₂.support,
      w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        bulk correlator k (h₂ k) c d m) := by
  classical
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  let term : BorelCohomologyRing (ComplexPoint Y.over) ℂ → ℕ →
      BorelCohomologyRing (ComplexPoint Y.over) ℂ := fun h k =>
    w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
      bulk correlator k (h k) c d m
  have hzero : ∀ (h : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ), h k = 0 →
      term h k = 0 := by
    intro h k hk
    show w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
      bulk correlator k (h k) c d m = 0
    rw [hk, EquivariantConnection.productCoefficient_zero_left pairing
      (equivariantBulkDegree degree) bulk correlator k c d m hcorr_left, smul_zero]
  have hterm : ∀ k : ℕ, term (h₁ + h₂) k = term h₁ k + term h₂ k := by
    intro k
    show w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
      bulk correlator k ((h₁ + h₂) k) c d m =
        w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
          bulk correlator k (h₁ k) c d m +
        w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
          bulk correlator k (h₂ k) c d m
    rw [DirectSum.add_apply,
      EquivariantConnection.productCoefficient_add_left pairing (equivariantBulkDegree degree)
        bulk correlator k (h₁ k) (h₂ k) c d m hcorr_left, smul_add]
  have step1 : (∑ k ∈ (h₁ + h₂).support, term (h₁ + h₂) k) =
      ∑ k ∈ h₁.support ∪ h₂.support ∪ (h₁ + h₂).support, term (h₁ + h₂) k := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hk
    exact hzero _ _ (DFinsupp.notMem_support_iff.mp hk)
  have step2 : (∑ k ∈ h₁.support, term h₁ k) =
      ∑ k ∈ h₁.support ∪ h₂.support ∪ (h₁ + h₂).support, term h₁ k := by
    apply Finset.sum_subset
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
    intro k _ hk
    exact hzero _ _ (DFinsupp.notMem_support_iff.mp hk)
  have step3 : (∑ k ∈ h₂.support, term h₂ k) =
      ∑ k ∈ h₁.support ∪ h₂.support ∪ (h₁ + h₂).support, term h₂ k := by
    apply Finset.sum_subset
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
    intro k _ hk
    exact hzero _ _ (DFinsupp.notMem_support_iff.mp hk)
  show (∑ k ∈ (h₁ + h₂).support, term (h₁ + h₂) k) =
    (∑ k ∈ h₁.support, term h₁ k) + ∑ k ∈ h₂.support, term h₂ k
  rw [step1, step2, step3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => hterm k

/-- Complex homogeneity of a support sum of product coefficients weighted by a
degree-dependent integer scalar. -/
theorem support_sum_productCoefficient_smul
    (pairing : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (bulk : ∀ j : Idx, (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) (equivariantBulkDegree degree j) : Type))
    (correlator : letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hcorr_left : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d n ((x + y) :: rest) =
        correlator d n (x :: rest) + correlator d n (y :: rest))
    (hcorr_smul_left :
      letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (n : ℕ)
      (p : Polynomial ℂ) (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (rest : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      correlator d n ((p • x) :: rest) = p • correlator d n (x :: rest))
    (w : ℕ → ℤ) (r : ℂ)
    (h : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (c : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    (∑ k ∈ (r • h).support,
      w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        bulk correlator k ((r • h) k) c d m) =
    r • (∑ k ∈ h.support,
      w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        bulk correlator k (h k) c d m) := by
  classical
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  let term : BorelCohomologyRing (ComplexPoint Y.over) ℂ → ℕ →
      BorelCohomologyRing (ComplexPoint Y.over) ℂ := fun h k =>
    w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
      bulk correlator k (h k) c d m
  have hzero : ∀ (h : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ), h k = 0 →
      term h k = 0 := by
    intro h k hk
    show w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
      bulk correlator k (h k) c d m = 0
    rw [hk, EquivariantConnection.productCoefficient_zero_left pairing
      (equivariantBulkDegree degree) bulk correlator k c d m hcorr_left, smul_zero]
  have hterm : ∀ k : ℕ, term (r • h) k = r • term h k := by
    intro k
    show w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
      bulk correlator k ((r • h) k) c d m =
        r • (w k • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
          bulk correlator k (h k) c d m)
    rw [DirectSum.smul_apply,
      EquivariantConnection.productCoefficient_smul_left pairing (equivariantBulkDegree degree)
        bulk correlator k r (h k) c d m hcorr_smul_left
        (fun r x => polynomial_C_smul_eq Y r x),
      smul_comm]
  have hL : (∑ k ∈ (r • h).support, term (r • h) k) =
      ∑ k ∈ h.support ∪ (r • h).support, term (r • h) k := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hk
    exact hzero _ _ (DFinsupp.notMem_support_iff.mp hk)
  have hR : (∑ k ∈ h.support, term h k) =
      ∑ k ∈ h.support ∪ (r • h).support, term h k := by
    apply Finset.sum_subset Finset.subset_union_left
    intro k _ hk
    exact hzero _ _ (DFinsupp.notMem_support_iff.mp hk)
  show (∑ k ∈ (r • h).support, term (r • h) k) = r • ∑ k ∈ h.support, term h k
  rw [hL, hR, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => hterm k

local notation "H" => BorelCohomologyRing (ComplexPoint Y.over) ℂ
local notation "M" => ↥(effectiveNumericalCurveClasses Y.structureMap)

/-- Additivity of the quantum product coefficient formula in its first coefficient family. -/
theorem equivariantQuantumProductFormula_add_left
    (basis : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H, ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      M → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (inputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
    (x₁ x₂ y : M → (Idx →₀ ℕ) → H) (d : M) (m : Idx →₀ ℕ) :
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
        (x₁ + x₂) y d m =
      equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x₁ y d m +
        equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x₂ y d m := by
  classical
  let : Module (Polynomial ℂ) H :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator inputs
  have hcorr_left : ∀ (d : M) (n : ℕ) (x y : H) (rest : List H),
      correlator d n ((x + y) :: rest) =
        correlator d n (x :: rest) + correlator d n (y :: rest) := by
    intro d n x y rest
    simpa using hlin.1 d n [] x y rest
  simp only [equivariantQuantumProductFormula_eq]
  by_cases hsf : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m
  · simp only [ite_eq_left hsf]
    have hinner : ∀ (e f : M × M) (p s : (Idx →₀ ℕ) × (Idx →₀ ℕ)),
        (∑ k ∈ ((x₁ + x₂) e.1 p.1).support,
          (EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
              EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
              (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
                (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0)) •
            EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
              (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
              correlator k (((x₁ + x₂) e.1 p.1) k) (y f.1 s.1) f.2 s.2) =
        (∑ k ∈ (x₁ e.1 p.1).support,
          (EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
              EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
              (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
                (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0)) •
            EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
              (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
              correlator k (x₁ e.1 p.1 k) (y f.1 s.1) f.2 s.2) +
        (∑ k ∈ (x₂ e.1 p.1).support,
          (EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
              EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
              (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
                (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0)) •
            EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
              (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
              correlator k (x₂ e.1 p.1 k) (y f.1 s.1) f.2 s.2) := by
      intro e f p s
      exact support_sum_productCoefficient_add Y degree pairing
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t)) correlator
        hcorr_left
        (fun k => EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
            EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
            (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
              (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0))
        (x₁ e.1 p.1) (x₂ e.1 p.1) (y f.1 s.1) f.2 s.2
    simp only [hinner, Finset.sum_add_distrib]
  · simp [hsf]

/-- Complex homogeneity of the quantum product coefficient formula in its first coefficient
family. -/
theorem equivariantQuantumProductFormula_smul_left
    (basis : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H, ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      M → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (inputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
    (r : ℂ) (x y : M → (Idx →₀ ℕ) → H) (d : M) (m : Idx →₀ ℕ) :
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
        (r • x) y d m =
      r • equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x y d m := by
  classical
  let : Module (Polynomial ℂ) H :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator inputs
  have hcorr_left : ∀ (d : M) (n : ℕ) (x y : H) (rest : List H),
      correlator d n ((x + y) :: rest) =
        correlator d n (x :: rest) + correlator d n (y :: rest) := by
    intro d n x y rest
    simpa using hlin.1 d n [] x y rest
  have hcorr_smul_left : ∀ (d : M) (n : ℕ) (p : Polynomial ℂ) (x : H) (rest : List H),
      correlator d n ((p • x) :: rest) = p • correlator d n (x :: rest) := by
    intro d n p x rest
    simpa using hlin.2 d n [] p x rest
  simp only [equivariantQuantumProductFormula_eq]
  by_cases hsf : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m
  · simp only [ite_eq_left hsf]
    have hinner : ∀ (e f : M × M) (p s : (Idx →₀ ℕ) × (Idx →₀ ℕ)),
        (∑ k ∈ ((r • x) e.1 p.1).support,
          (EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
              EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
              (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
                (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0)) •
            EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
              (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
              correlator k (((r • x) e.1 p.1) k) (y f.1 s.1) f.2 s.2) =
        r • (∑ k ∈ (x e.1 p.1).support,
          (EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
              EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
              (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
                (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0)) •
            EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
              (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
              correlator k (x e.1 p.1 k) (y f.1 s.1) f.2 s.2) := by
      intro e f p s
      have hx : (r • x) e.1 p.1 = r • (x e.1 p.1) := rfl
      rw [hx]
      exact support_sum_productCoefficient_smul Y degree pairing
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t)) correlator
        hcorr_left hcorr_smul_left
        (fun k => EquivariantConnection.mergeSign (equivariantBulkOdd degree) p.1 p.2 *
            EquivariantConnection.mergeSign (equivariantBulkOdd degree) s.1 s.2 *
            (-1 : ℤ) ^ (if Odd k then TauCeti.oddDegree
              (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 else 0))
        r (x e.1 p.1) (y f.1 s.1) f.2 s.2
    simp only [hinner, Finset.smul_sum]
  · simp [hsf]

/-- Additivity of the quantum product coefficient formula in its second coefficient family. -/
theorem equivariantQuantumProductFormula_add_right
    (basis : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H, ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      M → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (inputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
    (x y₁ y₂ : M → (Idx →₀ ℕ) → H) (d : M) (m : Idx →₀ ℕ) :
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
        x (y₁ + y₂) d m =
      equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x y₁ d m +
        equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x y₂ d m := by
  classical
  let : Module (Polynomial ℂ) H :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator inputs
  have hpc : ∀ (k : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) k : Type)) (c₁ c₂ : H) (d : M) (m : Idx →₀ ℕ),
      EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator k a (c₁ + c₂) d m =
      EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator k a c₁ d m +
      EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator k a c₂ d m := by
    intro k a c₁ c₂ d m
    exact EquivariantConnection.productCoefficient_add_right pairing (equivariantBulkDegree degree)
      (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t)) correlator
      k a c₁ c₂ d m hlin.1
  simp only [equivariantQuantumProductFormula_eq]
  by_cases hsf : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m
  · simp only [ite_eq_left hsf]
    simp only [Pi.add_apply, hpc, smul_add, Finset.sum_add_distrib]
  · simp [hsf]

/-- Complex homogeneity of the quantum product coefficient formula in its second coefficient
family. -/
theorem equivariantQuantumProductFormula_smul_right
    (basis : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H, ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      M → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (inputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
    (r : ℂ) (x y : M → (Idx →₀ ℕ) → H) (d : M) (m : Idx →₀ ℕ) :
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
        x (r • y) d m =
      r • equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x y d m := by
  classical
  let : Module (Polynomial ℂ) H :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hlin := geometricBorelCorrelator_slot_linear Y pairing correlator inputs
  let β : ℕ → Type := fun t =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)
  have hpc : ∀ (k : ℕ) (a : β k) (c : H) (d : M) (m : Idx →₀ ℕ),
      EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator k a (r • c) d m =
      r • EquivariantConnection.productCoefficient pairing (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator k a c d m := by
    intro k a c d m
    exact EquivariantConnection.productCoefficient_smul_right pairing (equivariantBulkDegree degree)
      (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t)) correlator
      k a r c d m hlin.1 hlin.2
      (fun k x j hj => by
        rw [polynomial_C_smul_eq Y r (DirectSum.of β k x)] at hj
        rw [DirectSum.smul_apply] at hj
        by_cases hjk : j = k
        · subst hjk
          exact Iff.rfl
        · exfalso
          have h0 : (DirectSum.of β k x) j = 0 :=
            DirectSum.of_eq_of_ne (β := β) k j x hjk
          rw [h0, smul_zero] at hj
          exact hj rfl)
      (fun r x => polynomial_C_smul_eq Y r x)
  have hcomm : ∀ (z : ℤ) (r : ℂ) (v : H), z • (r • v) = r • (z • v) :=
    fun z r v => smul_comm z r v
  simp only [equivariantQuantumProductFormula_eq]
  by_cases hsf : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m
  · simp only [ite_eq_left hsf]
    simp only [Pi.smul_apply, hpc, hcomm, Finset.smul_sum]
  · simp [hsf]

/-- Homogeneity of the quantum product coefficient formula: if the coefficient families of two
elements are homogeneous of degrees `w₁` and `w₂`, every coefficient of the product formula is
homogeneous of degree `w₁ + w₂ - deg(d) - bulkweight(m)`. -/
theorem equivariantQuantumProductFormula_mem_borelIntegerDegree
    (basis : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H, ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      M → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (inputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
    (x y : M → (Idx →₀ ℕ) → H) (w₁ w₂ : ℤ)
    (hx : ∀ (q : M) (m' : Idx →₀ ℕ),
      TauCeti.OddSquarefree (EquivariantConnection.parity (equivariantBulkOdd degree)) m' →
      x q m' ∈ borelIntegerDegree (ComplexPoint Y.over)
        (w₁ - novikovCurveDegree Y q - equivariantBulkMonomialWeight degree m'))
    (hy : ∀ (q : M) (m' : Idx →₀ ℕ),
      TauCeti.OddSquarefree (EquivariantConnection.parity (equivariantBulkOdd degree)) m' →
      y q m' ∈ borelIntegerDegree (ComplexPoint Y.over)
        (w₂ - novikovCurveDegree Y q - equivariantBulkMonomialWeight degree m'))
    (d : M) (m : Idx →₀ ℕ) :
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator x y d m
      ∈ borelIntegerDegree (ComplexPoint Y.over)
        (w₁ + w₂ - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
  classical
  let : Module (Polynomial ℂ) H :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  let β : ℕ → Type := fun t =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) t : Type)
  let : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let : Finset.HasAntidiagonal (Idx →₀ ℕ) := inferInstance
  have hpair : ∀ u v : H,
      IsGeometricBorelDescendantValue Y 3 0 ![u, v, 1] (fun _ => 0) (pairing u v) :=
    inputs.1
  have hcor : ∀ (d' : M) (xs : List H) (b : H),
      IsGeometricBorelDescendantValue Y (xs ++ [b]).length d' (xs ++ [b]).get
        (fun i => if i.val = xs.length then 0 else 0) (correlator d' 0 xs b) := by
    intro d' xs b
    simpa using inputs.2 d' 0 xs b
  rw [equivariantQuantumProductFormula_eq]
  dsimp only
  by_cases hsf : TauCeti.OddSquarefree
      (EquivariantConnection.parity (equivariantBulkOdd degree)) m
  · rw [ite_eq_left hsf]
    apply Submodule.sum_mem
    intro e he
    apply Submodule.sum_mem
    intro f hf
    apply Submodule.sum_mem
    intro p hp
    apply Submodule.sum_mem
    intro s hs
    apply Submodule.sum_mem
    intro k hk
    have he_sum : e.1 + e.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    have hf_sum : f.1 + f.2 = e.2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hf
    have hp_sum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hs_sum : s.1 + s.2 = p.2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hs
    have hp1_le : p.1 ≤ m := by
      rw [← hp_sum, Finsupp.le_iff]
      intro a _
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    have hp2_le : p.2 ≤ m := by
      rw [← hp_sum, Finsupp.le_iff]
      intro a _
      rw [Finsupp.add_apply]
      omega
    have hs1_le : s.1 ≤ p.2 := by
      rw [← hs_sum, Finsupp.le_iff]
      intro a _
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    have hsf_p1 : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) p.1 :=
      hsf.mono hp1_le
    have hsf_s1 : TauCeti.OddSquarefree
        (EquivariantConnection.parity (equivariantBulkOdd degree)) s.1 :=
      hsf.mono (le_trans hs1_le hp2_le)
    let Dx : ℤ := w₁ - novikovCurveDegree Y e.1 - equivariantBulkMonomialWeight degree p.1
    let Dy : ℤ := w₂ - novikovCurveDegree Y f.1 - equivariantBulkMonomialWeight degree s.1
    have hxmem : x e.1 p.1 ∈ borelIntegerDegree (ComplexPoint Y.over) Dx := by
      have h := hx e.1 p.1 hsf_p1
      simpa [Dx] using h
    have hymem : y f.1 s.1 ∈ borelIntegerDegree (ComplexPoint Y.over) Dy := by
      have h := hy f.1 s.1 hsf_s1
      simpa [Dy] using h
    have hk_supp : x e.1 p.1 k ≠ 0 := DFinsupp.mem_support_iff.mp hk
    have hkDx : (k : ℤ) = Dx := by
      by_contra hne
      have hzero := (mem_borelIntegerDegree_iff (R := ℂ) (ComplexPoint Y.over) Dx
        (x e.1 p.1)).mp hxmem k hne
      exact hk_supp hzero
    have hy_eq : y f.1 s.1 = 0 ∨ ∃ ky : ℕ, (ky : ℤ) = Dy ∧
        y f.1 s.1 = DirectSum.of β ky (y f.1 s.1 ky) := by
      by_cases hDy : 0 ≤ Dy
      · right
        refine ⟨Dy.toNat, Int.toNat_of_nonneg hDy, ?_⟩
        ext j
        by_cases hj : j = Dy.toNat
        · subst hj
          simp [DirectSum.of_eq_same]
        · have hjDy : (j : ℤ) ≠ Dy := by
            intro hjeq
            apply hj
            have : (j : ℤ) = (Dy.toNat : ℤ) := by rw [hjeq, Int.toNat_of_nonneg hDy]
            exact_mod_cast this
          have hzero := (mem_borelIntegerDegree_iff (R := ℂ) (ComplexPoint Y.over) Dy
            (y f.1 s.1)).mp hymem j hjDy
          rw [hzero, DirectSum.of_eq_of_ne (β := β) Dy.toNat j
            (y f.1 s.1 Dy.toNat) hj]
      · left
        ext j
        have hneg : Dy < 0 := lt_of_not_ge hDy
        have hjDy : (j : ℤ) ≠ Dy := by omega
        exact (mem_borelIntegerDegree_iff (R := ℂ) (ComplexPoint Y.over) Dy
          (y f.1 s.1)).mp hymem j hjDy
    have hdegsum1 : novikovCurveDegree Y e.1 + novikovCurveDegree Y f.1 +
        novikovCurveDegree Y f.2 = novikovCurveDegree Y d := by
      have h1 : novikovCurveDegree Y (f.1 + f.2) = novikovCurveDegree Y e.2 := by rw [hf_sum]
      have h2 : novikovCurveDegree Y (e.1 + e.2) = novikovCurveDegree Y d := by rw [he_sum]
      rw [map_add] at h1 h2
      omega
    have hWsum : equivariantBulkMonomialWeight degree p.1 +
        equivariantBulkMonomialWeight degree s.1 +
        equivariantBulkMonomialWeight degree s.2 =
        equivariantBulkMonomialWeight degree m := by
      have h1 : equivariantBulkMonomialWeight degree (s.1 + s.2) =
          equivariantBulkMonomialWeight degree p.2 := by rw [hs_sum]
      have h2 : equivariantBulkMonomialWeight degree (p.1 + p.2) =
          equivariantBulkMonomialWeight degree m := by rw [hp_sum]
      rw [equivariantBulkMonomialWeight_add] at h1 h2
      omega
    have hPCmem : EquivariantConnection.productCoefficient pairing
        (equivariantBulkDegree degree)
        (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
        correlator k (x e.1 p.1 k) (y f.1 s.1) f.2 s.2 ∈
        borelIntegerDegree (ComplexPoint Y.over)
          (w₁ + w₂ - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
      rw [mem_borelIntegerDegree_iff]
      intro l hl
      by_contra hcomp
      rcases hy_eq with hyzero | ⟨ky, hkyD, hyof⟩
      · rw [hyzero, EquivariantConnection.productCoefficient_zero_right pairing
          (equivariantBulkDegree degree)
          (fun t => equivariantBulkClass Y φ t (equivariantBulkDegree degree t))
          correlator k (x e.1 p.1 k) f.2 s.2] at hcomp
        exact hcomp rfl
      · rw [hyof, EquivariantConnection.productCoefficient_eq] at hcomp
        have hodd_fun : equivariantBulkOdd degree =
            fun j => decide (Odd (equivariantBulkDegree degree j)) := by
          funext j
          exact equivariantBulkOdd_apply degree j
        rw [← hodd_fun] at hcomp
        have hdeg := productCoefficient_component_eq (Y := Y) (degree := degree) (φ := φ)
          pairing correlator hpair hcor f.2 s.2 k ky
          (x e.1 p.1 k) (y f.1 s.1 ky) l hcomp
        dsimp only [Dx, Dy] at hkDx hkyD
        have hleq : (l : ℤ) = w₁ + w₂ - novikovCurveDegree Y d -
            equivariantBulkMonomialWeight degree m := by
          omega
        exact hl hleq
    exact zsmul_mem hPCmem _
  · rw [ite_eq_right hsf]
    exact (borelIntegerDegree (ComplexPoint Y.over)
      (w₁ + w₂ - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m)).zero_mem

/-- Existence of a coefficient family in the graded Novikov and bulk completion for the
quantum product formula on homogeneous coefficient families. -/
theorem equivariantQuantumProductFormula_exists_of_homogeneous
    (basis : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H, ⇑b = φ)
    (homogeneous : ∀ j k, k ≠ degree j → φ j k = 0)
    (pairing : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : letI : Module (Polynomial ℂ) H :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      M → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (inputs : GeometricBorelFundamentalSolutionInputs Y pairing correlator)
    (x y : M → (Idx →₀ ℕ) → H) (w₁ w₂ : ℤ)
    (hx : ∀ (q : M) (m' : Idx →₀ ℕ),
      TauCeti.OddSquarefree (EquivariantConnection.parity (equivariantBulkOdd degree)) m' →
      x q m' ∈ borelIntegerDegree (ComplexPoint Y.over)
        (w₁ - novikovCurveDegree Y q - equivariantBulkMonomialWeight degree m'))
    (hy : ∀ (q : M) (m' : Idx →₀ ℕ),
      TauCeti.OddSquarefree (EquivariantConnection.parity (equivariantBulkOdd degree)) m' →
      y q m' ∈ borelIntegerDegree (ComplexPoint Y.over)
        (w₂ - novikovCurveDegree Y q - equivariantBulkMonomialWeight degree m')) :
    ∃ z : gradedNovikovBulkCompletion ℂ H
        (borelIntegerGrading (ComplexPoint Y.over)) M
        (novikovCurveDegree Y) (ampleNovikovEnergy Y ω) (equivariantBulkDegree degree),
      ∀ (d : M) (mb : BulkIndex[equivariantBulkDegree degree]),
        gradedNovikovBulkCoeff ℂ H
          (borelIntegerGrading (ComplexPoint Y.over)) M
          (novikovCurveDegree Y) (ampleNovikovEnergy Y ω) (equivariantBulkDegree degree)
          d mb z =
        equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
          x y d (equivariantBulkDecode degree mb) := by
  classical
  let c : M → BulkIndex[equivariantBulkDegree degree] → H := fun d mb =>
    equivariantQuantumProductFormula Y ω degree φ basis homogeneous pairing correlator
      x y d (equivariantBulkDecode degree mb)
  have hhom : ∀ q mb, c q mb ∈ (borelIntegerGrading
      (ComplexPoint Y.over)).piece
        ((w₁ + w₂) - novikovCurveDegree Y q -
          (CountableSuperPolynomialAlgebra.monomialBidegree
            (equivariantBulkDegree degree) mb).1) := by
    intro q mb
    have hmem := equivariantQuantumProductFormula_mem_borelIntegerDegree
      Y ω degree φ basis homogeneous pairing correlator inputs x y w₁ w₂ hx hy q
      (equivariantBulkDecode degree mb)
    rw [borelIntegerGrading_piece]
    rw [monomialBidegree_fst_decode]
    exact hmem
  obtain ⟨z, hz⟩ := gradedNovikovBulkCompletion_exists_of_homogeneous ℂ
    (borelIntegerGrading (ComplexPoint Y.over))
    (novikovCurveDegree Y) (ampleNovikovEnergy Y ω) (equivariantBulkDegree degree)
    (effectiveCurveEnergy_finite Y ω)
    (w₁ + w₂) c hhom
  exact ⟨z, hz⟩

end

end HodgeAtoms
