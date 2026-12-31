module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_kernel_identity
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.kernel_spec.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.constant_loops_span
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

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
  (ω : AmpleRealDivisorClass (W'[X, I]).scheme) (degree : Index' → ℕ)
  (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index' → BorelCohomologyRing F'[X, I] ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The positive (extended Seidel) section formula on polynomial loops is determined by
homogeneous constant insertions at the two ends. The two scalar actions differ:
the first translates the equivariant parameter and the second negates z. -/
theorem forwardSectionPairing_of_homogeneous_constant :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
    let KS : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk false
    let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
        L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
      masterLocalizedPairing X I r hr hcodim g
    let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopFlip F'[X, I]).toLinearMap
    let Sh := masterRationalShiftComp X I r hr hcodim g degree (1 : ℤ)
    (∀ (a b : BorelCohomologyRing F'[X, I] ℂ) (na nb : ℕ),
      (∀ j, j ≠ na → a j = 0) → (∀ j, j ≠ nb → b j = 0) →
      ∀ (q : D'[X, I]) (mb : BulkMonomial'[degree]),
        Q (KS q mb (borelLoopToRational F'[X, I] (Polynomial.C a)))
          (flip (borelLoopToRational F'[X, I] (Polynomial.C b))) =
        bulkPairingConvolution degree Q par flip
          (Sh (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C a))))
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C b))) q mb) →
    ∀ (p p' : loop'[X, I]) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      Q (KS q mb (borelLoopToRational F'[X, I] p))
        (flip (borelLoopToRational F'[X, I] p')) =
        bulkPairingConvolution degree Q par flip
          (Sh (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p)))
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  refine fun hsec => ?_
  intro p p' q mb
  let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  let KS : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk false
  let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
      L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
    masterLocalizedPairing X I r hr hcodim g
  let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopFlip F'[X, I]).toLinearMap
  let Sh := masterRationalShiftComp X I r hr hcodim g degree (1 : ℤ)
  let H := BorelCohomologyRing F'[X, I] ℂ
  let L := L'[X, I]
  let c : H → L := fun a => borelLoopToRational F'[X, I] (Polynomial.C a)
  have test_induction (P : L → Prop)
      (base : ∀ (a : H) (n : ℕ), (∀ j, j ≠ n → a j = 0) → P (c a))
      (add : ∀ x y, P x → P y → P (x + y))
      (scale : ∀ (s : A) x, P x → P (s • x)) (u : loop'[X, I]) :
      P (borelLoopToRational F'[X, I] u) := by
    have h0 : P (c 0) := base 0 0 (fun _ _ => rfl)
    have hc : ∀ a : H, P (c a) := by
      intro a
      induction a using DirectSum.induction_on with
      | zero => exact h0
      | of n x =>
        exact base _ n (fun j hj => DirectSum.of_eq_of_ne _ _ _ hj)
      | add a b ha hb =>
        have hab : c (a + b) = c a + c b := by simp [c]
        rw [hab]
        exact add _ _ ha hb
    rw [borelLoopToRational_apply, one_tmul_eq_sum_smul_constant F'[X, I] u]
    refine Finset.sum_induction _ P add (by simpa [c] using h0) fun i _ => scale _ _ ?_
    simpa only [c, borelLoopToRational_apply] using hc (u.coeff i)
  let R := fun (v : L) => Sh (fun e m => KM e m v)
  let τ := homogeneousParameterTranslationAlgEquiv ℂ (1 : ℤ)
  have hKM : ∀ e m (s : A) (x : L), KM e m (s • x) = s • KM e m x :=
    fun e m s x => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk e
      (bulkIndexExponent (d := degree) m)).map_smul s x
  let look := fun (x : L) => masterRationalShiftAt X I r hr hcodim g degree
    (fun e m => KM e m x)
  have hlook_add : ∀ x y t m, look (x + y) t m = look x t m + look y t m := by
    intro x y t m
    simp only [look, masterRationalShiftAt_apply]
    split <;> simp only [map_add, add_zero]
  have hlook_smul : ∀ (s : A) x t m, look (s • x) t m = s • look x t m := by
    intro s x t m
    simp only [look, masterRationalShiftAt_apply]
    split <;> simp only [hKM, smul_zero]
  have hR_add : ∀ x y e m, R (x + y) e m = R x e m + R y e m := by
    intro x y e m
    dsimp only [look] at hlook_add
    simp only [R, Sh, masterRationalShiftComp_apply, hlook_add]
    simp only [map_add]
    ac_rfl
  have hR_smul : ∀ (s : A) x e m, R (s • x) e m = τ s • R x e m := by
    intro s x e m
    dsimp only [look] at hlook_smul
    simp only [R, Sh, masterRationalShiftComp_apply, hlook_smul,
      masterBulkShiftComponentX_semilinear, masterBulkShiftComponentZ_semilinear,
      masterBulkShiftComponentXt_semilinear, τ, smul_add]
  have hpar : ∀ (n : ℕ) (s : A) (x : L), (par ^ n) (s • x) = s • (par ^ n) x := by
    intro n s x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp]
      exact (localizedBorelLoopParity F'[X, I]).toLinearMap.map_smul _ _
  have hflip : ∀ (s : A) (x : L), flip (s • x) = homogeneousParameterNegateZ ℂ s • flip x :=
    fun s x => localizedBorelLoopFlip_smul F'[X, I] s x
  have hQ : ∀ (s : A) (x y : L), Q (s • x) y = s • Q x y := by
    intro s x y
    rw [map_smul, LinearMap.smul_apply]
  let B := fun (x y : L) => bulkPairingConvolution degree Q par flip
    (R x) (fun e m => KM e m y) q mb
  have hleft : ∀ (s : A) (x y : L), B (s • x) y = τ s • B x y := by
    intro s x y
    simp only [B, bulkPairingConvolution_def, Finset.smul_sum, hR_smul, hpar, hQ]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have hright : ∀ (s : A) (x y : L), B x (s • y) = homogeneousParameterNegateZ ℂ s • B x y := by
    intro s x y
    simp only [B, bulkPairingConvolution_def, Finset.smul_sum, hKM, hflip, map_smul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  let P := fun (x y : L) => Q (KS q mb x) (flip y) = B x y
  refine test_induction (fun y => P (borelLoopToRational F'[X, I] p) y) ?_ ?_ ?_ p'
  · intro b nb hb
    refine test_induction (fun x => P x (c b)) ?_ ?_ ?_ p
    · exact fun a na ha => hsec a b na nb ha hb q mb
    · intro x y hx hy
      dsimp only [P] at hx hy ⊢
      rw [map_add, map_add, LinearMap.add_apply, hx, hy]
      simp only [B, bulkPairingConvolution_def, hR_add, map_add, LinearMap.add_apply,
        smul_add, Finset.sum_add_distrib]
    · intro s x hx
      have hs : KS q mb (s • x) = τ s • KS q mb x :=
        masterLocalizedSeidelKernel_smul X I r hr hcodim g degree bulk hbulk false q mb s x
      dsimp only [P] at hx ⊢
      rw [hs, hQ, hx, hleft]
  · intro x y hx hy
    dsimp only [P] at hx hy ⊢
    rw [map_add, map_add, hx, hy]
    simp only [B, bulkPairingConvolution_def, map_add, smul_add, Finset.sum_add_distrib]
  · intro s y hy
    dsimp only [P] at hy ⊢
    rw [hflip, map_smul, hy, hright]

end HodgeAtoms

