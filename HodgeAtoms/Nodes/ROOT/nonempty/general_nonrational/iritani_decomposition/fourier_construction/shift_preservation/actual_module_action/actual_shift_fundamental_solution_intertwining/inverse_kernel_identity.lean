module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.convolution_order
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The odd monomial sign against the empty odd monomial on the left is 1. -/
theorem oddMonomialSign_empty_left (d : {a : ℕ // 0 < a} → ℕ)
    (s : Finset OddIdx[d]) : oddMonomialSign d ∅ s = 1 := by
  rw [oddMonomialSign_def]
  have h0 : Finsupp.indicator (∅ : Finset OddIdx[d]) (fun _ _ => (1 : ℕ)) = 0 := by
    ext a
    simp [Finsupp.indicator]
  rw [h0]
  simp

/-- Signed bulk convolution is additive in the first family of coefficients. -/
theorem bulkPairingConvolution_sub_left
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (f₁ f₂ g : M → BulkIndex[d] → L) (q : M) (mb : BulkIndex[d]) :
    bulkPairingConvolution d Q par flip (fun q' m' => f₁ q' m' - f₂ q' m') g q mb =
      bulkPairingConvolution d Q par flip f₁ g q mb -
        bulkPairingConvolution d Q par flip f₂ g q mb := by
  simp only [bulkPairingConvolution_def, map_sub, LinearMap.sub_apply, smul_sub,
    Finset.sum_sub_distrib]

/-- Convolution of a kernel with the delta family at `(0, ∅)` evaluated at `v` is the kernel
applied to `v`. -/
theorem bulkKernelConvolution_delta
    {L M : Type} [AddCommGroup L] [Module ℂ L]
    [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (K : M → BulkIndex[d] → (L →ₗ[ℂ] L)) (v : L) (q : M) (mb : BulkIndex[d]) :
    bulkKernelConvolution d K
        (fun q' m' => if q' = 0 ∧ m' = (0, ∅) then v else 0) q mb =
      K q mb v := by
  classical
  let δ : M → BulkIndex[d] → L :=
    fun q' m' => if q' = 0 ∧ m' = (0, ∅) then v else 0
  have h1 : (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset,
          oddMonomialSign d (mb.2 \ t) t • K e.1 (p.1, t) (δ e.2 (p.2, mb.2 \ t))) =
      ∑ p ∈ Finset.antidiagonal mb.1, ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K q (p.1, t) (δ 0 (p.2, mb.2 \ t)) := by
    refine Finset.sum_eq_single (q, 0) ?_ ?_ |>.trans ?_
    · intro e he hne
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_
      have heq : e.1 + e.2 = q := Finset.mem_antidiagonal.mp he
      have he2 : e.2 ≠ 0 := by
        intro h0
        apply hne
        exact Prod.ext (by rw [← heq, h0, add_zero]) h0
      have hδ0 : δ e.2 (p.2, mb.2 \ t) = 0 := by
        dsimp only [δ]
        split_ifs with h
        · exact absurd h.1 he2
        · rfl
      rw [hδ0, map_zero, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero q)) hnot
    · rfl
  have h2 : (∑ p ∈ Finset.antidiagonal mb.1, ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K q (p.1, t) (δ 0 (p.2, mb.2 \ t))) =
      ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K q (mb.1, t) (δ 0 (0, mb.2 \ t)) := by
    refine Finset.sum_eq_single (mb.1, 0) ?_ ?_ |>.trans ?_
    · intro p hp hne
      refine Finset.sum_eq_zero fun t _ => ?_
      have hp' : p.1 + p.2 = mb.1 := Finset.mem_antidiagonal.mp hp
      have hp2 : p.2 ≠ 0 := by
        intro h0
        apply hne
        exact Prod.ext (by rw [← hp', h0, add_zero]) h0
      have hδ0 : δ 0 (p.2, mb.2 \ t) = 0 := by
        dsimp only [δ]
        split_ifs with h
        · exact absurd (congrArg Prod.fst h.2) hp2
        · rfl
      rw [hδ0, map_zero, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero mb.1)) hnot
    · rfl
  have h3 : (∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K q (mb.1, t) (δ 0 (0, mb.2 \ t))) =
      K q mb v := by
    refine (Finset.sum_eq_single mb.2 ?_ ?_).trans ?_
    · intro t ht hne
      have hsub : t ⊆ mb.2 := Finset.mem_powerset.mp ht
      have hδ0 : δ 0 (0, mb.2 \ t) = 0 := by
        dsimp only [δ]
        split_ifs with h
        · exfalso
          apply hne
          have hs : mb.2 \ t = ∅ := congrArg Prod.snd h.2
          exact ((Finset.sdiff_eq_empty_iff_subset.mp hs).antisymm hsub).symm
        · rfl
      rw [hδ0, map_zero, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl mb.2)) hnot
    · rw [Finset.sdiff_self, oddMonomialSign_empty_left]
      simp [δ]
  rw [bulkKernelConvolution_def]
  change (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
      ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K e.1 (p.1, t) (δ e.2 (p.2, mb.2 \ t))) = _
  rw [h1, h2, h3]

/-- The kernel-identity assembly step: if the section pairing formula and localized unitarity
hold, then the convolution kernel `K * K'` acts on `v` like `Sh` applied to the coefficient
family `q,m ↦ K q m v`. -/
theorem kernel_identity_of_unitarity_and_section
    {A L M : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q) (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (hpar : ∀ v, par (par v) = v)
    (K K' : M → BulkIndex[d] → (L →ₗ[ℂ] L))
    (hKpar : ∀ (q : M) (m : BulkIndex[d]) (v : L),
      par (K q m v) = ((-1 : ℤ) ^ m.2.card) • K q m (par v))
    (hK0 : K 0 (0, ∅) = LinearMap.id)
    {ι : Type*} (test : ι → L)
    (hQ : ∀ u : L, (∀ i, Q u (flip (test i)) = 0) → u = 0)
    (Sh : (M → BulkIndex[d] → L) → M → BulkIndex[d] → L)
    (v : L)
    (hsec : ∀ (i : ι) (q : M) (mb : BulkIndex[d]),
      Q (K' q mb v) (flip (test i)) =
        bulkPairingConvolution d Q par flip (Sh (fun q' m' => K q' m' v))
          (fun q' m' => K q' m' (test i)) q mb)
    (hunit0 : ∀ (w : L) (i : ι),
      bulkPairingConvolution d Q par flip (fun q' m' => K q' m' w)
        (fun q' m' => K q' m' (test i)) 0 (0, ∅) = Q w (flip (test i)))
    (hunitne : ∀ (w : L) (i : ι) (q : M) (mb : BulkIndex[d]),
      ¬ (q = 0 ∧ mb = (0, ∅)) →
      bulkPairingConvolution d Q par flip (fun q' m' => K q' m' w)
        (fun q' m' => K q' m' (test i)) q mb = 0)
    (q : M) (mb : BulkIndex[d]) :
    (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
      ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t •
          (K e.1 (p.1, t)).comp (K' e.2 (p.2, mb.2 \ t))) v =
      Sh (fun q' m' => K q' m' v) q mb := by
  classical
  let δ : M → BulkIndex[d] → L :=
    fun q' m' => if q' = 0 ∧ m' = (0, ∅) then v else 0
  let starK : M → BulkIndex[d] → (L →ₗ[ℂ] L) := fun q' m' =>
    ∑ e ∈ Finset.antidiagonal q', ∑ p ∈ Finset.antidiagonal m'.1,
      ∑ t ∈ m'.2.powerset,
        oddMonomialSign d (m'.2 \ t) t •
          (K e.1 (p.1, t)).comp (K' e.2 (p.2, m'.2 \ t))
  have hdeltaK' : bulkKernelConvolution d K' δ = fun q' m' => K' q' m' v := by
    funext q' m'
    exact bulkKernelConvolution_delta d K' v q' m'
  have hstar_conv : ∀ q' m', starK q' m' v =
      bulkKernelConvolution d K (fun q'' m'' => K' q'' m'' v) q' m' := by
    intro q' m'
    have h1 : bulkKernelConvolution d starK δ q' m' = starK q' m' v :=
      bulkKernelConvolution_delta d starK v q' m'
    have h2 : bulkKernelConvolution d K (bulkKernelConvolution d K' δ) q' m' =
        bulkKernelConvolution d starK δ q' m' :=
      bulkKernelConvolution_assoc d K K' δ q' m'
    rw [← h1, ← h2, hdeltaK']
  have hPCstar : ∀ (i : ι) (q' : M) (mb' : BulkIndex[d]),
      bulkPairingConvolution d Q par flip
        (fun q'' m'' => starK q'' m'' v)
        (fun q'' m'' => K q'' m'' (test i)) q' mb' =
      Q (K' q' mb' v) (flip (test i)) := by
    intro i q' mb'
    have hrew : (fun q'' m'' => starK q'' m'' v) =
        bulkKernelConvolution d K (fun q'' m'' => K' q'' m'' v) := by
      funext q'' m''
      exact hstar_conv q'' m''
    rw [hrew, bulkPairingConvolution_conv d Q par flip hpar K hKpar
      (fun q'' m'' => K' q'' m'' v) (fun q'' m'' => K q'' m'' (test i)) q' mb']
    have hinner : ∀ e ∈ Finset.antidiagonal q', ∀ p ∈ Finset.antidiagonal mb'.1,
        ∀ U ∈ mb'.2.powerset,
        oddMonomialSign d (mb'.2 \ U) U •
          bulkPairingConvolution d Q par flip
            (fun q'' m'' => K q'' m'' (K' e.1 (p.1, mb'.2 \ U) v))
            (fun q'' m'' => K q'' m'' (test i)) e.2 (p.2, U) =
        oddMonomialSign d (mb'.2 \ U) U •
          (if e.2 = 0 ∧ (p.2, U) = (0, ∅) then
            Q (K' e.1 (p.1, mb'.2 \ U) v) (flip (test i)) else 0) := by
      intro e _ p _ U _
      by_cases h : e.2 = 0 ∧ (p.2, U) = (0, ∅)
      · rw [if_pos h]
        rcases h with ⟨he, hmb⟩
        rw [he, hmb, hunit0 (K' e.1 (p.1, mb'.2 \ U) v) i]
      · rw [if_neg h]
        rw [hunitne (K' e.1 (p.1, mb'.2 \ U) v) i e.2 (p.2, U) h]
    rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun p hp =>
      Finset.sum_congr rfl fun U hU => hinner e he p hp U hU]
    have h1 : (∑ e ∈ Finset.antidiagonal q', ∑ p ∈ Finset.antidiagonal mb'.1,
          ∑ U ∈ mb'.2.powerset,
            oddMonomialSign d (mb'.2 \ U) U •
              (if e.2 = 0 ∧ (p.2, U) = (0, ∅) then
                Q (K' e.1 (p.1, mb'.2 \ U) v) (flip (test i)) else 0)) =
        ∑ p ∈ Finset.antidiagonal mb'.1, ∑ U ∈ mb'.2.powerset,
          oddMonomialSign d (mb'.2 \ U) U •
            (if (p.2, U) = (0, ∅) then
              Q (K' q' (p.1, mb'.2 \ U) v) (flip (test i)) else 0) := by
      rw [Finset.sum_eq_single (q', 0) ?_ ?_]
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun U _ => ?_
        simp
      · intro e he hne
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun U _ => ?_
        have heq : e.1 + e.2 = q' := Finset.mem_antidiagonal.mp he
        have he2 : e.2 ≠ 0 := by
          intro h0
          apply hne
          exact Prod.ext (by rw [← heq, h0, add_zero]) h0
        have hcond : ¬ (e.2 = 0 ∧ (p.2, U) = (0, ∅)) := fun h => he2 h.1
        simp only [hcond, ite_false, smul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero q')) hnot
    have h2 : (∑ p ∈ Finset.antidiagonal mb'.1, ∑ U ∈ mb'.2.powerset,
          oddMonomialSign d (mb'.2 \ U) U •
            (if (p.2, U) = (0, ∅) then
              Q (K' q' (p.1, mb'.2 \ U) v) (flip (test i)) else 0)) =
        ∑ U ∈ mb'.2.powerset,
          oddMonomialSign d (mb'.2 \ U) U •
            (if U = ∅ then Q (K' q' (mb'.1, mb'.2 \ U) v) (flip (test i)) else 0) := by
      rw [Finset.sum_eq_single (mb'.1, 0) ?_ ?_]
      · refine Finset.sum_congr rfl fun U _ => ?_
        simp
      · intro p hp hne
        refine Finset.sum_eq_zero fun U _ => ?_
        have hp' : p.1 + p.2 = mb'.1 := Finset.mem_antidiagonal.mp hp
        have hp2 : p.2 ≠ 0 := by
          intro h0
          apply hne
          exact Prod.ext (by rw [← hp', h0, add_zero]) h0
        have hcond : ¬ ((p.2, U) = ((0 : EvenIdx[d] →₀ ℕ), ∅)) := by
          intro h
          exact hp2 (congrArg Prod.fst h)
        simp only [hcond, ite_false, smul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero mb'.1)) hnot
    have h3 : (∑ U ∈ mb'.2.powerset,
          oddMonomialSign d (mb'.2 \ U) U •
            (if U = ∅ then Q (K' q' (mb'.1, mb'.2 \ U) v) (flip (test i)) else 0)) =
        Q (K' q' mb' v) (flip (test i)) := by
      refine (Finset.sum_eq_single ∅ ?_ ?_).trans ?_
      · intro U _ hne
        have hcond : ¬ (U = ∅) := hne
        simp only [hcond, ite_false, smul_zero]
      · intro hnot
        exact absurd (Finset.empty_mem_powerset mb'.2) hnot
      · simp only [ite_true, Finset.sdiff_empty, oddMonomialSign_empty_right]
        simp
    rw [h1, h2, h3]
  let N : M → BulkIndex[d] → L := fun q' mb' =>
    Sh (fun q'' m'' => K q'' m'' v) q' mb' - starK q' mb' v
  have hN : ∀ (i : ι) (q' : M) (mb' : BulkIndex[d]),
      bulkPairingConvolution d Q par flip N
        (fun q'' m'' => K q'' m'' (test i)) q' mb' = 0 := by
    intro i q' mb'
    rw [bulkPairingConvolution_sub_left]
    have hpc := hPCstar i q' mb'
    change bulkPairingConvolution d Q par flip
        (Sh (fun q'' m'' => K q'' m'' v))
        (fun q'' m'' => K q'' m'' (test i)) q' mb' -
      bulkPairingConvolution d Q par flip
        (fun q'' m'' => starK q'' m'' v)
        (fun q'' m'' => K q'' m'' (test i)) q' mb' = 0
    rw [hpc, ← hsec i q' mb']
    exact sub_self _
  have hzero : N q mb = 0 :=
    bulkPairingConvolution_triangular d wt hwt hwtpos hcan Q par flip K hK0 test hQ N hN q mb
  have : Sh (fun q'' m'' => K q'' m'' v) q mb = starK q mb v := sub_eq_zero.mp hzero
  exact this.symm

section Concrete

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct

set_option quotPrecheck false

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index'" => {a : ℕ // 0 < a}
local notation "W'[" X ", " I "]" => masterEquivariantTarget X I
local notation "F'[" X ", " I "]" => ComplexPoint (W'[X, I]).over
local notation "D'[" X ", " I "]" => effectiveNumericalCurveClasses (W'[X, I]).structureMap
local notation "L'[" X ", " I "]" => LocalizedBorelLoopCohomology F'[X, I] ℂ
local notation "loop'[" X ", " I "]" => BorelLoopCohomologyRing F'[X, I] ℂ
local notation "BulkMonomial'[" degree "]" =>
  (({a : Index' // Even (degree a)} →₀ ℕ) × Finset {a : Index' // Odd (degree a)})

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T', projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Conditional form of the inverse-shift kernel identity from localized unitarity and the
section pairing formula, with the parity hypothesis separated. -/
theorem inverse_kernel_identity_of_unitarity_and_section
    (ω : AmpleRealDivisorClass (W'[X, I]).scheme) (degree : Index' → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Index' → BorelCohomologyRing (ComplexPoint (W'[X, I]).over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
    let KS : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true
    let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
        L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
      masterLocalizedPairing X I r hr hcodim g
    let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopFlip F'[X, I]).toLinearMap
    let Sh := masterRationalShiftComp X I r hr hcodim g degree (-1)
    (∀ (v : L'[X, I]) (p' : loop'[X, I]) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q v (flip (borelLoopToRational F'[X, I] p')) else 0) →
    (∀ (p p' : loop'[X, I]) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      Q (KS q mb (borelLoopToRational F'[X, I] p))
        (flip (borelLoopToRational F'[X, I] p')) =
        bulkPairingConvolution degree Q par flip
          (Sh (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p)))
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb) →
    (∀ (q : D'[X, I]) (m : BulkMonomial'[degree]) (v : L'[X, I]),
      par (KM q m v) = ((-1 : ℤ) ^ m.2.card) • KM q m (par v)) →
    ∀ (q : D'[X, I]) (mb : BulkMonomial'[degree]) (p : loop'[X, I]),
      (∑ e ∈ Finset.antidiagonal q, ∑ p0 ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset,
          oddMonomialSign degree (mb.2 \ t) t •
            (KM e.1 (p0.1, t)).comp (KS e.2 (p0.2, mb.2 \ t)))
        (borelLoopToRational F'[X, I] p) =
        Sh (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p)) q mb := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  refine fun hunit hsec hKpar => ?_
  intro q mb p
  let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  let KS : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
    masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true
  let Q : L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ]
      L'[X, I] →ₗ[HomogeneousParameterLocalization ℂ] HomogeneousParameterLocalization ℂ :=
    masterLocalizedPairing X I r hr hcodim g
  let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
    (localizedBorelLoopFlip F'[X, I]).toLinearMap
  let Sh := masterRationalShiftComp X I r hr hcodim g degree (-1)
  let test : loop'[X, I] → L'[X, I] := fun p' => borelLoopToRational F'[X, I] p'
  have hK0 : KM 0 (0, ∅) = LinearMap.id := by
    dsimp only [KM]
    rw [bulkIndexExponent_zero, equivariantFundamentalSolutionCoefficient_zero_zero]
    ext x
    rfl
  have hpar : ∀ v, par (par v) = v := fun v => localizedBorelLoopParity_invol F'[X, I] v
  have hwtpos : ∀ q : D'[X, I], q ≠ 0 →
      0 < ((ampleCurveEnergy (W'[X, I]).structureMap ω).comp (D'[X, I]).subtype) q :=
    fun q hq => (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      (W'[X, I]).structureMap ω).1 q hq
  have hwt : ∀ q : D'[X, I],
      0 ≤ ((ampleCurveEnergy (W'[X, I]).structureMap ω).comp (D'[X, I]).subtype) q := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp
    · exact le_of_lt (hwtpos q hq)
  have hQ : ∀ u : L'[X, I],
      (∀ i, Q u (flip (test i)) = 0) → u = 0 := by
    intro u hu
    exact masterLocalizedPairing_nondegenerate X I r hr hcodim g u
      (fun p' => by simpa [Q, flip, test] using hu p')
  have hmain := kernel_identity_of_unitarity_and_section
    (d := degree)
    ((ampleCurveEnergy (W'[X, I]).structureMap ω).comp (D'[X, I]).subtype)
    hwt hwtpos (fun _ _ _ h => add_right_cancel h)
    Q par flip hpar KM KS hKpar hK0 test hQ Sh
    (borelLoopToRational F'[X, I] p)
    (by
      intro i q' mb'
      simpa [Q, flip, test, Sh, KS, KM] using hsec p i q' mb')
    (by
      intro w i
      have h := hunit w i 0 (0, ∅)
      simpa [Q, par, flip, test, KM] using h)
    (by
      intro w i q' mb' hne
      have h := hunit w i q' mb'
      rw [if_neg hne] at h
      simpa [Q, par, flip, test, KM] using h)
    q mb
  simpa [Q, par, flip, Sh, KM, KS, test] using hmain

end Concrete

end HodgeAtoms
