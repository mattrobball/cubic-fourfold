module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.stationary_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.support_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.filtration_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.coefficient_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
public import HodgeAtoms.Nodes.def.iritani.master_fourier_images.convolution_sum

public noncomputable section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]

/-- The fixed Laurent graded completion used by the center stationary chart. -/
noncomputable abbrev chartLaur : LaurentGradedCompletionData ℂ 2 (-2) :=
  laurentGradedCompletion ℂ 2 (by decide) (-2) (by decide)

instance chartLaurCommRingInst : CommRing chartLaur.1 := chartLaur.2.1

instance chartLaurAlgebraInst : Algebra ℂ chartLaur.1 := chartLaur.2.2.1

/-- The cone-bulk completion package used by the center stationary chart. -/
noncomputable abbrev chartTgt
    {Λ : Type} [AddCommGroup Λ] (QW : AddSubmonoid Λ) (degC : ↥QW →+ ℤ)
    (wt : ↥QW →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (dseq : Pos → ℕ) :
    @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq :=
  @coneBulkGradedCompletion ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
    chartLaur.2.2.2.1 chartLaur.2.2.2.2.2.1 chartLaur.2.2.2.2.2.2.1
    chartLaur.2.2.2.2.2.2.2.2.1 ↥QW inferInstance degC wt hwt dseq

/-- The algebra equivalence from the stored carrier of a cone-bulk package to its degreewise
completion. -/
noncomputable def chartAlgEquiv
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : Pos → ℕ} (tgt : ConeBulkCompletionData R S GS M degM wt d) :
    ↥tgt.algebra ≃ₐ[R] coneBulkCompletedAlgebra tgt :=
  (eqToIso tgt.algebra_eq).toAlgEquiv

/-- The linear scalar coefficient map of the fixed Laurent completion. -/
noncomputable def chartLaurCoeffLinear (j : ℕ) (k : ℤ) : chartLaur.1 →ₗ[ℂ] ℂ :=
  chartLaur.presentation.coefficient j k

/-- The scalar coefficient map of the fixed Laurent completion. -/
noncomputable def chartLaurCoeff (j : ℕ) (k : ℤ) (s : chartLaur.1) : ℂ :=
  chartLaurCoeffLinear j k s

theorem chartLaurCoeff_apply (j : ℕ) (k : ℤ) (s : chartLaur.1) :
    chartLaurCoeff j k s = chartLaur.presentation.coefficient j k s := by
  unfold chartLaurCoeff chartLaurCoeffLinear
  rfl

theorem chartLaurCoeff_zero (j : ℕ) (k : ℤ) :
    chartLaurCoeff j k 0 = 0 := by
  unfold chartLaurCoeff chartLaurCoeffLinear
  exact map_zero _

/-- The polynomial map of the fixed Laurent completion. -/
noncomputable def chartLaurPolynomialMap
    (f : LaurentPolynomial (Polynomial ℂ)) : chartLaur.1 :=
  chartLaur.presentation.polynomialMap f

/-- The Laurent monomial `a^k` in the fixed Laurent completion. -/
noncomputable def chartLaurT (k : ℤ) : chartLaur.1 :=
  chartLaurPolynomialMap (LaurentPolynomial.T k)

open scoped Classical in
/-- The linear coefficient extractor at a chart index: at `((j,k), beta), (p, o)` it reads the
coefficient of `z^j a^k` in the cone-bulk coefficient at `beta` and the bulk monomial
determined by `(p,o)`, and is zero when an odd exponent exceeds one. -/
noncomputable def chartCoeffHom
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ}
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (i : CIdx[↥QW, dseq]) : ↥tgt.algebra →+ ℂ :=
  if h : ∀ a, i.2.2 a ≤ 1 then
    let ν : BulkIdx[dseq] := (i.2.1, i.2.2.support)
    let coeff : degreewiseBulkCoordinateCompletion tgt.quotData →ₗ[ℂ] ℂ :=
      (chartLaur.presentation.coefficient i.1.1.1 i.1.1.2).comp
        (coneBulkCoefficient tgt i.1.2 ν)
    coeff.toAddMonoidHom.comp
      { toFun := chartAlgEquiv tgt
        map_zero' := (chartAlgEquiv tgt).map_zero
        map_add' := (chartAlgEquiv tgt).map_add }
  else 0

@[simp] theorem chartCoeffHom_apply_of_le_one
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ}
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (i : CIdx[↥QW, dseq]) (x : ↥tgt.algebra)
    (h : ∀ a, i.2.2 a ≤ 1) :
    chartCoeffHom tgt i x =
      chartLaurCoeff i.1.1.1 i.1.1.2
        (coneBulkCoefficient tgt i.1.2 (i.2.1, i.2.2.support)
          (chartAlgEquiv tgt x)) := by
  unfold chartCoeffHom chartLaurCoeff
  rw [dif_pos h]
  rfl

theorem chartCoeffHom_apply_of_not_le_one
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ}
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (i : CIdx[↥QW, dseq]) (x : ↥tgt.algebra)
    (h : ¬ ∀ a, i.2.2 a ≤ 1) :
    chartCoeffHom tgt i x = 0 := by
  unfold chartCoeffHom
  rw [dif_neg h]
  rfl

theorem chartBulkIndicator_le_one {d : Pos → ℕ} (s : Finset (OddIdx[d])) :
    ∀ a, chartBulkIndicator s a ≤ 1 := by
  intro a
  rw [chartBulkIndicator_apply]
  split_ifs <;> simp

theorem chartBulkIndicator_support {d : Pos → ℕ} (s : Finset (OddIdx[d])) :
    (chartBulkIndicator s).support = s := by
  ext a
  by_cases ha : a ∈ s
  · simp [Finsupp.mem_support_iff, chartBulkIndicator_apply, ha]
  · simp [Finsupp.mem_support_iff, chartBulkIndicator_apply, ha]

theorem chartCoeffHom_mul_support
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (x y : ↥tgt.algebra) (i : CIdx[↥QW, dseq])
    (hne : chartCoeffHom tgt i (x * y) ≠ 0) :
    ∃ a b : CIdx[↥QW, dseq], a + b = i ∧
      chartCoeffHom tgt a x ≠ 0 ∧ chartCoeffHom tgt b y ≠ 0 := by
  classical
  rcases i with ⟨⟨⟨j, k⟩, β⟩, ⟨p0, o⟩⟩
  by_cases hsq : ∀ a, o a ≤ 1
  · rw [chartCoeffHom_apply_of_le_one tgt (((j, k), β), (p0, o)) (x * y) hsq] at hne
    let ν : BulkIdx[dseq] := (p0, o.support)
    let X := chartAlgEquiv tgt x
    let Y := chartAlgEquiv tgt y
    have hXY : chartAlgEquiv tgt (x * y) = X * Y := (chartAlgEquiv tgt).map_mul x y
    rw [hXY] at hne
    rw [coneBulkCoefficient_mul tgt X Y β ν] at hne
    have hlin : chartLaurCoeff j k
        (∑ e ∈ Finset.antidiagonal β, ∑ p ∈ Finset.antidiagonal ν.1,
          ∑ s ∈ ν.2.powerset,
            oddMonomialSign dseq s (ν.2 \ s) •
              (coneBulkCoefficient tgt e.1 (p.1, s) X *
                coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y)) =
        ∑ e ∈ Finset.antidiagonal β, ∑ p ∈ Finset.antidiagonal ν.1,
          ∑ s ∈ ν.2.powerset,
            oddMonomialSign dseq s (ν.2 \ s) •
              chartLaurCoeff j k
                (coneBulkCoefficient tgt e.1 (p.1, s) X *
                  coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) := by
      simp only [chartLaurCoeff, map_sum, map_zsmul]
    rw [hlin] at hne
    obtain ⟨e, he, hne_e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨p, hp, hne_p⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_e
    obtain ⟨s, hs, hne_s⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_p
    have hprod_coeff :
        chartLaurCoeff j k
          (coneBulkCoefficient tgt e.1 (p.1, s) X *
            coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) ≠ 0 := by
      intro h0
      apply hne_s
      rw [h0, smul_zero]
    have hlaur_eq :
        chartLaurCoeff j k
          (coneBulkCoefficient tgt e.1 (p.1, s) X *
            coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) =
        ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal j,
          chartLaurCoeff q.1 a (coneBulkCoefficient tgt e.1 (p.1, s) X) *
            chartLaurCoeff q.2 (k - a)
              (coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) := by
      have h := (laurentCoefficient_mul (-2) chartLaur
        (coneBulkCoefficient tgt e.1 (p.1, s) X)
        (coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) j k).2
      simpa [chartLaurCoeff, chartLaurCoeffLinear] using h
    have hfin_ne : (∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal j,
        chartLaurCoeff q.1 a (coneBulkCoefficient tgt e.1 (p.1, s) X) *
          chartLaurCoeff q.2 (k - a)
            (coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y)) ≠ 0 := by
      rwa [← hlaur_eq]
    obtain ⟨aInt, haInt_ne⟩ := finsum_ne_zero_exists hfin_ne
    obtain ⟨q, hq_mem, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero haInt_ne
    have hq1 : chartLaurCoeff q.1 aInt
        (coneBulkCoefficient tgt e.1 (p.1, s) X) ≠ 0 := by
      intro h0
      exact hq_ne (by rw [h0, zero_mul])
    have hq2 : chartLaurCoeff q.2 (k - aInt)
        (coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) ≠ 0 := by
      intro h0
      exact hq_ne (by rw [h0, mul_zero])
    have hqsum : q.1 + q.2 = j := by
      simpa using (Finset.mem_antidiagonal.mp hq_mem)
    have hpsum : p.1 + p.2 = ν.1 := by
      simpa using (Finset.mem_antidiagonal.mp hp)
    have hesum : e.1 + e.2 = β := by
      simpa using (Finset.mem_antidiagonal.mp he)
    have hs_sub : s ⊆ ν.2 := Finset.mem_powerset.mp hs
    have hodd : chartBulkIndicator s + chartBulkIndicator (ν.2 \ s) = o := by
      ext x
      rw [Finsupp.add_apply, chartBulkIndicator_apply, chartBulkIndicator_apply]
      have hxs : x ∈ s → x ∈ ν.2 := fun h => hs_sub h
      have hdiff : x ∈ ν.2 \ s ↔ x ∈ ν.2 ∧ x ∉ s := Finset.mem_sdiff
      have hle := hsq x
      by_cases hx1 : x ∈ s
      · have hx2 : x ∈ ν.2 := hxs hx1
        have hnot : x ∉ ν.2 \ s := by simp [hdiff, hx1]
        have hne0 : o x ≠ 0 := Finsupp.mem_support_iff.mp hx2
        have hpos : 0 < o x := Nat.pos_of_ne_zero hne0
        have hox : o x = 1 := by omega
        rw [ite_eq_left hx1, ite_eq_right hnot, add_zero, hox]
      · by_cases hx2 : x ∈ ν.2
        · have hmem : x ∈ ν.2 \ s := by simp [hdiff, hx2, hx1]
          have hne0 : o x ≠ 0 := Finsupp.mem_support_iff.mp hx2
          have hpos : 0 < o x := Nat.pos_of_ne_zero hne0
          have hox : o x = 1 := by omega
          rw [ite_eq_right hx1, ite_eq_left hmem, zero_add, hox]
        · have hmem : x ∉ ν.2 \ s := by simp [hdiff, hx2]
          have hox : o x = 0 := Finsupp.notMem_support_iff.mp hx2
          rw [ite_eq_right hx1, ite_eq_right hmem, add_zero, hox]
    let a : CIdx[↥QW, dseq] := (((q.1, aInt), e.1), (p.1, chartBulkIndicator s))
    let b : CIdx[↥QW, dseq] :=
      (((q.2, k - aInt), e.2), (p.2, chartBulkIndicator (ν.2 \ s)))
    have hadd : a + b = (((j, k), β), (p0, o)) := by
      refine Prod.ext ?_ ?_
      · refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ ?_
          · exact hqsum
          · show aInt + (k - aInt) = k
            omega
        · exact hesum
      · refine Prod.ext ?_ ?_
        · exact hpsum
        · exact hodd
    have ha_le : ∀ x, a.2.2 x ≤ 1 := chartBulkIndicator_le_one s
    have hb_le : ∀ x, b.2.2 x ≤ 1 := chartBulkIndicator_le_one (ν.2 \ s)
    have ha_coeff : chartCoeffHom tgt a x =
        chartLaurCoeff q.1 aInt (coneBulkCoefficient tgt e.1 (p.1, s) X) := by
      rw [chartCoeffHom_apply_of_le_one tgt a x ha_le]
      change chartLaurCoeff q.1 aInt
        (coneBulkCoefficient tgt e.1 (p.1, (chartBulkIndicator s).support) X) = _
      rw [chartBulkIndicator_support]
    have hb_coeff : chartCoeffHom tgt b y =
        chartLaurCoeff q.2 (k - aInt)
          (coneBulkCoefficient tgt e.2 (p.2, ν.2 \ s) Y) := by
      rw [chartCoeffHom_apply_of_le_one tgt b y hb_le]
      change chartLaurCoeff q.2 (k - aInt)
        (coneBulkCoefficient tgt e.2
          (p.2, (chartBulkIndicator (ν.2 \ s)).support) Y) = _
      rw [chartBulkIndicator_support]
    refine ⟨a, b, hadd, ?_, ?_⟩
    · rw [ha_coeff]
      exact hq1
    · rw [hb_coeff]
      exact hq2
  · exfalso
    exact hne (chartCoeffHom_apply_of_not_le_one tgt (((j, k), β), (p0, o)) (x * y) hsq)

/-- The additive submonoid of allowed chart indices: no positive power of `z` and the pole
order bounded below by the superadditive bound. -/
noncomputable def chartAllowed
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {N : ℕ} {dseq : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')) :
    AddSubmonoid (CIdx[↥QW, dseq]) where
  carrier := {i | i.1.1.1 = 0 ∧
    -(bound i.1.2.val (chartBulkToM e i.2) : ℤ) ≤ i.1.1.2}
  zero_mem' := by
    refine ⟨rfl, ?_⟩
    show -(bound (0 : ↥QW).val (chartBulkToM e (0 : CBulk[dseq])) : ℤ) ≤ (0 : ℤ)
    rw [chartBulkToM_zero (d := dseq) e]
    simp [hb0]
  add_mem' := by
    intro x y hx hy
    obtain ⟨hxj, hxk⟩ := hx
    obtain ⟨hyj, hyk⟩ := hy
    refine ⟨?_, ?_⟩
    · show x.1.1.1 + y.1.1.1 = 0
      omega
    · show -(bound (x.1.2 + y.1.2).val
          (chartBulkToM e (x.2 + y.2)) : ℤ) ≤ x.1.1.2 + y.1.1.2
      have hflat : chartBulkToM e (x.2 + y.2) =
          chartBulkToM e x.2 + chartBulkToM e y.2 := chartBulkToM_add e x.2 y.2
      have hb := hsup x.1.2.val x.1.2.2 y.1.2.val y.1.2.2
        (chartBulkToM e x.2) (chartBulkToM e y.2)
      have hbZ : (bound x.1.2.val (chartBulkToM e x.2) : ℤ) +
          (bound y.1.2.val (chartBulkToM e y.2) : ℤ) ≤
          (bound (x.1.2.val + y.1.2.val)
            (chartBulkToM e x.2 + chartBulkToM e y.2) : ℤ) := by
        exact_mod_cast hb
      rw [hflat]
      -- rewrite the subtype sum value
      have hsumval : (x.1.2 + y.1.2).val = x.1.2.val + y.1.2.val := rfl
      rw [hsumval]
      omega

/-- Membership in the allowed-index submonoid: no positive power of `z` and the pole order
bounded below by the superadditive bound. -/
theorem chartAllowed_mem_iff
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {N : ℕ} {dseq : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (i : CIdx[↥QW, dseq]) :
    i ∈ chartAllowed (degC := degC) e bound hb0 hsup ↔
      i.1.1.1 = 0 ∧ -(bound i.1.2.val (chartBulkToM e i.2) : ℤ) ≤ i.1.1.2 :=
  Iff.rfl

/-- The scalar coefficient of a Laurent polynomial under the polynomial map of the fixed
Laurent completion. -/
theorem chartLaurCoeff_polynomialMap (f : LaurentPolynomial (Polynomial ℂ))
    (j : ℕ) (k : ℤ) :
    chartLaurCoeff j k (chartLaurPolynomialMap f) = (f.coeff k).coeff j := by
  unfold chartLaurCoeff chartLaurCoeffLinear chartLaurPolynomialMap
  exact HodgeAtoms.coefficient_polynomialMap (by decide : (-2 : ℤ) < 0)
    chartLaur.presentation f j k

/-- The coefficient of `z^j a^k` in the unit of the fixed Laurent completion. -/
theorem chartLaurCoeff_one (j : ℕ) (k : ℤ) :
    chartLaurCoeff j k (1 : chartLaur.1) = if j = 0 ∧ k = 0 then 1 else 0 := by
  unfold chartLaurCoeff chartLaurCoeffLinear
  exact HodgeAtoms.laurentCoefficient_one chartLaur.presentation j k

/-- The coefficient of `z^j a^k` in the Laurent monomial `a^n` of the fixed completion. -/
theorem chartLaurT_coeff (n : ℤ) (j : ℕ) (k : ℤ) :
    chartLaurCoeff j k (chartLaurT n) = if j = 0 ∧ k = n then 1 else 0 := by
  unfold chartLaurT
  rw [chartLaurCoeff_polynomialMap]
  have hT : LaurentPolynomial.T n =
      LaurentPolynomial.C (1 : Polynomial ℂ) * LaurentPolynomial.T n := by simp
  rw [hT, LaurentPolynomial.coeff_C_mul_T]
  by_cases hk : n = k
  · subst hk
    by_cases hj : j = 0
    · subst hj
      simp [Polynomial.coeff_one]
    · simp [hj, Polynomial.coeff_one]
  · simp [hk, Ne.symm hk, Polynomial.coeff_zero]

end HodgeAtoms
