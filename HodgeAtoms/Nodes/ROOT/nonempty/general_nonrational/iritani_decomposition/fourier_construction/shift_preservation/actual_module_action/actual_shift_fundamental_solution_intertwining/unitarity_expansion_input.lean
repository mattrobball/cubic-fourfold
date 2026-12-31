module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_geometric_expansion

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.expansion_flip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.expansion_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.expansion_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.expansion_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.expansion_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
public noncomputable section


open scoped BigOperators

namespace HodgeAtoms

open scoped Classical

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index'" => {a : ℕ // 0 < a}
local notation "W'[" X ", " I "]" => masterEquivariantTarget X I
local notation "F'[" X ", " I "]" => ComplexPoint (W'[X, I]).over
local notation "D'[" X ", " I "]" => effectiveNumericalCurveClasses (W'[X, I]).structureMap
local notation "L'[" X ", " I "]" => LocalizedBorelLoopCohomology F'[X, I] ℂ
local notation "loop'[" X ", " I "]" => BorelLoopCohomologyRing F'[X, I] ℂ
local notation "BulkMonomial'[" degree "]" =>
  (({a : Index' // Even (degree a)} →₀ ℕ) × Finset {a : Index' // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T', projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "H[" X ", " I "]" => BorelCohomologyRing F'[X, I] ℂ

/-- Assume the localized pairing agrees with the geometric realization on constant Borel classes of the master blowup. For any homogeneous polynomial basis starting with the unit and geometric fundamental solution inputs, the pairing of two nonpositive Laurent expansions, with the first loop acted on by parity s times and the second flipped, expands by Cauchy convolution of the basis pairings with signs from parity and flip. -/
@[blueprint "HodgeAtoms.masterLocalizedPairing_expansion_of_constants"]
theorem masterLocalizedPairing_expansion_of_constants :
    let test := (algebraMap A (LocalizedBorelLoopCohomology PUnit.{1} ℂ)).toAddMonoidHom
    let embed := (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)).toRingHom.toAddMonoidHom
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : Module (Polynomial ℂ) H[X, I] :=
      Module.compHom H[X, I] (Polynomial.aeval (R := ℂ) (borelLambda F'[X, I] ℂ)).toRingHom
    let Q := masterLocalizedPairing X I r hr hcodim g
    let par := (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip := (localizedBorelLoopFlip F'[X, I]).toLinearMap
    (∀ a b : BorelCohomologyRing F'[X, I] ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F'[X, I] (Polynomial.C a))
          (borelLoopToRational F'[X, I] (Polynomial.C b)) =
        algebraMap (MvPolynomial Bool ℂ) A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W'[X, I]
            (masterTarget_action_coordinates g)).2.choose a b)) ) →
    (∀ (L : ℕ) (basis : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H[X, I])
      (deg : Fin (L + 1) → ℕ), basis 0 = 1 →
      (∀ j k, k ≠ deg j → (basis j) k = 0) →
      ∀ (B : H[X, I] ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H[X, I])
        (cor : D'[X, I] → ℕ → List H[X, I] → Module.Dual (Polynomial ℂ) H[X, I]),
      GeometricBorelFundamentalSolutionInputs (W'[X, I]) B cor →
      ∀ (u v : L'[X, I]) (x y : ℕ → H[X, I]) (s : ℕ),
      BorelLoopExpansionAtInfinity F'[X, I] ℂ u (fun k => if k ≤ 0 then x (-k).toNat else 0) →
      BorelLoopExpansionAtInfinity F'[X, I] ℂ v (fun k => if k ≤ 0 then y (-k).toNat else 0) →
      BorelLoopExpansionAtInfinity PUnit.{1} ℂ (test (Q ((par ^ s) u) (flip v)))
        (fun k => if k ≤ 0 then embed (∑ j ∈ Finset.range ((-k).toNat + 1),
          (-1 : Polynomial ℂ) ^ ((-k).toNat - j) *
          ∑ t, basis.repr (x j) t * (-1 : Polynomial ℂ) ^ ((deg t % 2) * s) *
            B (basis t) (y ((-k).toNat - j))) else 0)) := by
  intro test embed
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) H[X, I] :=
    Module.compHom H[X, I] (Polynomial.aeval (R := ℂ) (borelLambda F'[X, I] ℂ)).toRingHom
  intro Q par flip hc L basis deg _ hb B cor hin u v x y s hu hv
  have uniq := (geometricBorelFundamentalSolutionInputs_unique W'[X, I]
    (masterTarget_action_coordinates g) _ B _ cor
    (geometricBorelFundamentalSolutionRealization W'[X, I]
      (masterTarget_action_coordinates g)).2.choose_spec.choose_spec hin).1
  have const (a b : H[X, I]) :
      Q (borelLoopToRational F'[X, I] (Polynomial.C a))
        (borelLoopToRational F'[X, I] (Polynomial.C b)) =
        algebraMap (MvPolynomial Bool ℂ) A (Polynomial.aeval (R := ℂ)
          (MvPolynomial.X true) (B a b)) := by
    rw [← uniq]
    exact hc a b
  have mult (a b : H[X, I]) : B (a*b) 1 = B a b := by
    rw [← uniq]
    exact (geometricBorelFundamentalSolutionRealization_choose_mul_unit X I g a b).symm
  let l : H[X, I] →ₗ[ℂ] Polynomial ℂ :=
    { toFun := fun a => B a 1
      map_add' := by intro a b; rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro z a
        have h : z • a = Polynomial.C z • a := by
          change z • a = Polynomial.aeval (R := ℂ) (borelLambda F'[X, I] ℂ) (Polynomial.C z) * a
          rw [Polynomial.aeval_C, Algebra.smul_def]
        rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact (Polynomial.smul_eq_C_mul z).symm }
  have hl (c : Polynomial ℂ) (a : H[X, I]) :
      l (Polynomial.aeval (R := ℂ) (borelLambda F'[X, I] ℂ) c * a) = c * l a := by
    change B (c • a) 1 = c * B a 1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  let T := Q.flip (borelLoopToRational F'[X, I] (Polynomial.C 1))
  have hp : ∀ (w : L'[X, I]) (a : ℤ → H[X, I]), BorelLoopExpansionAtInfinity F'[X, I] ℂ w a →
      BorelLoopExpansionAtInfinity F'[X, I] ℂ (localizedBorelLoopParity F'[X, I] w)
        (fun i => borelCohomologyParity F'[X, I] (a i)) := fun _ _ h => borelLoopExpansionAtInfinity_parity h
  have hf : BorelLoopExpansionAtInfinity F'[X, I] ℂ (flip v)
      (fun i => (-1 : ℂ)^i • (if i ≤ 0 then y (-i).toNat else 0)) := borelLoopExpansionAtInfinity_flip _ hv
  let xp (s j : ℕ) := ((borelCohomologyParity F'[X, I]).toLinearMap ^ s) (x j)
  let yp (j : ℕ) := (-1 : ℂ)^j • y j
  have hx (n : ℕ) : BorelLoopExpansionAtInfinity F'[X, I] ℂ ((par ^ n) u)
      (fun i => if i ≤ 0 then xp n (-i).toNat else 0) := by
    induction n with
    | zero => simpa [xp] using hu
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have h := hp _ _ ih
      simpa only [xp, pow_succ', mul_apply_eq_comp, apply_ite (borelCohomologyParity F'[X, I]),
        map_zero, AlgEquiv.toLinearMap_apply] using! h
  have hy : BorelLoopExpansionAtInfinity F'[X, I] ℂ (flip v)
      (fun i => if i ≤ 0 then yp (-i).toNat else 0) := by
    refine Eq.mp (congrArg (BorelLoopExpansionAtInfinity F'[X, I] ℂ (flip v)) ?_) hf
    funext i
    by_cases hi : i ≤ 0
    · simp only [hi, ↓reduceIte, yp]
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, ← inv_zpow, inv_neg, inv_one]
    · simp [hi]
  have hprod := borelLoopExpansionAtInfinity_mul_nonpos F'[X, I] ℂ (xp s) yp (hx s) hy
  have htest := borelLoopExpansionAtInfinity_linear_test T l hl (fun a => const a 1) hprod
  have hQ : Q ((par ^ s) u) (flip v) = T (((par ^ s) u) * flip v) :=
    masterLocalizedPairing_mul_one X I r hr hcodim g _ _
  rw [hQ]
  convert htest using 1
  funext i
  change (if i ≤ 0 then Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) _ else 0) = _
  split
  · apply congrArg (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k := (-i).toNat - j
    change _ = l (xp s j * ((-1 : ℂ)^k • y k))
    rw [mul_smul_comm, map_smul, Polynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
    congr 1
    change _ = B (xp s j * y k) 1
    rw [mult, show xp s j = _ from borelCohomologyParity_basis_pow F'[X, I] basis deg hb s (x j),
      map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, k]
  · rw [map_zero, map_zero]

end HodgeAtoms
