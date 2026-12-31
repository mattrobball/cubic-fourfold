module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete.api

public noncomputable section

open Filter
open scoped BigOperators DirectSum TensorProduct Topology
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]

/-- The Laurent monomial `a^k` of the fixed Laurent completion lies in degree `-2*k`. -/
theorem chartLaurT_mem_grading (k : ℤ) :
    chartLaurT k ∈ chartLaur.grading (-2 * k) := by
  apply HodgeAtoms.laurent_mem_grading_of_coefficient chartLaur.presentation (-2 * k)
  intro j k' h
  rw [← chartLaurCoeff_apply, chartLaurT_coeff] at h
  have hjk : j = 0 ∧ k' = k := by
    by_contra hnot
    rw [if_neg hnot] at h
    exact h rfl
  obtain ⟨hj, hk⟩ := hjk
  rw [hj, hk]
  ring

/-- Scalar multiplication is linear in the Laurent coefficient extractor. -/
theorem chartLaurCoeff_smul (a : ℂ) (x : chartLaur.1) (j : ℕ) (k : ℤ) :
    chartLaurCoeff j k (a • x) = a * chartLaurCoeff j k x := by
  rw [chartLaurCoeff_apply, chartLaurCoeff_apply, map_smul]
  simp [smul_eq_mul]

/-- A squarefree odd exponent function is recovered from its support by the indicator. -/
theorem chartBulkIndicator_of_le_one {d : Pos → ℕ} (o : OddIdx[d] →₀ ℕ)
    (ho : ∀ a, o a ≤ 1) :
    chartBulkIndicator o.support = o := by
  classical
  ext a
  rw [chartBulkIndicator_apply]
  by_cases ha : o a = 0
  · have hnot : a ∉ o.support := by simp [Finsupp.mem_support_iff, ha]
    simp [hnot, ha]
  · have hmem : a ∈ o.support := by simp [Finsupp.mem_support_iff, ha]
    have hpos : 0 < o a := Nat.pos_of_ne_zero ha
    have hle := ho a
    have h1 : o a = 1 := by omega
    simp [hmem, h1]

/-- The chart coefficient maps jointly separate points of the cone-bulk completion. -/
theorem chartCoeffHom_separation
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (x : ↥tgt.algebra)
    (hx : ∀ i, chartCoeffHom tgt i x = 0) : x = 0 := by
  classical
  have hcoeff : ∀ (β : ↥QW) (ν : BulkIdx[dseq]),
      coneBulkCoefficient tgt β ν (chartAlgEquiv tgt x) = 0 := by
    intro β ν
    apply LaurentCompletionPresentation.eq_zero_of_coefficient chartLaur.presentation
    intro j k
    let b : CBulk[dseq] := (ν.1, chartBulkIndicator ν.2)
    let i : CIdx[↥QW, dseq] := (((j, k), β), b)
    have hsq : ∀ a, b.2 a ≤ 1 := chartBulkIndicator_le_one ν.2
    have hzero : chartCoeffHom tgt i x = 0 := hx i
    rw [chartCoeffHom_apply_of_le_one tgt i x hsq] at hzero
    have hsupp : (chartBulkIndicator ν.2).support = ν.2 := chartBulkIndicator_support ν.2
    have hzero' : chartLaurCoeff j k
        (coneBulkCoefficient tgt β ν (chartAlgEquiv tgt x)) = 0 := by
      change chartLaurCoeff j k
        (coneBulkCoefficient tgt β (ν.1, (chartBulkIndicator ν.2).support)
          (chartAlgEquiv tgt x)) = 0 at hzero
      rwa [hsupp] at hzero
    rw [chartLaurCoeff_apply] at hzero'
    exact hzero'
  have hzero := coneBulkCoefficient_separation tgt (chartAlgEquiv tgt x) hcoeff
  apply (chartAlgEquiv tgt).injective
  rw [hzero]
  exact (chartAlgEquiv tgt).map_zero.symm

/-- Given a filtration `I` of the chart subalgebra that cuts off chart indices by weight, every
Cauchy sequence with increments in `I n` inside a fixed graded piece of the chart subalgebra
converges to an element of that piece. -/
theorem exists_chartSubalgebra_limit
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite)
    (δ : ℝ) (hδpos : 0 < δ)
    (I : ℕ → Ideal ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup))
    (hI : ∀ n (x : ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)),
      x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
        (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (i : ℤ × ZMod 2)
    (x : ℕ → ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup))
    (hxmem : ∀ n, x n ∈ chartSubalgebraGrading (tgt := tgt) (degC := degC)
      e bound hb0 hsup i)
    (hxstep : ∀ n, x (n + 1) - x n ∈ I n) :
    ∃ y ∈ chartSubalgebraGrading (tgt := tgt) (degC := degC) e bound hb0 hsup i,
      ∀ n, y - x n ∈ I n := by
  classical
  letI : GradedRing (chartAmbientStructure tgt).1 := (chartAmbientStructure tgt).2.1
  have hActual := chartAmbientStructure_actual tgt
  have hxgrade : ∀ n, (x n : ↥tgt.algebra) ∈ (chartAmbientStructure tgt).1 i := by
    intro n
    exact (mem_chartSubalgebraGrading_iff (tgt := tgt) (degC := degC) e bound hb0 hsup
      (x n) i).mp (hxmem n)
  have hxsub : ∀ n, ∀ c, chartCoeffHom tgt c (x n : ↥tgt.algebra) ≠ 0 →
      c ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup := by
    intro n c hc
    exact (chartSubalgebra_mem_iff_complete (tgt := tgt) (degC := degC) e bound hb0 hsup
      (x n : ↥tgt.algebra)).mp (x n).2 c hc
  have hanti : Antitone I := by
    intro m n hmn z hz
    rw [hI m z]
    have hzn : ∀ c, chartCoeffHom tgt c (z : ↥tgt.algebra) ≠ 0 →
        (n : ℝ) * δ ≤ chartIndexWeight wt e bound c := (hI n z).mp hz
    intro c hc
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hmul := mul_le_mul_of_nonneg_right hmnR hδpos.le
    exact le_trans hmul (hzn c hc)
  let dOf : ↥QW → BulkIdx[dseq] → ℤ := fun β ν =>
    i.1 - degC β - (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1
  let kOf : ↥QW → BulkIdx[dseq] → ℤ := fun β ν =>
    if h : ∃ k : ℤ, -2 * k = dOf β ν then Classical.choose h else 0
  have kOf_spec : ∀ (β : ↥QW) (ν : BulkIdx[dseq]),
      (∃ k : ℤ, -2 * k = dOf β ν) → -2 * kOf β ν = dOf β ν := by
    intro β ν h
    dsimp only [kOf]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let cOf : ↥QW → BulkIdx[dseq] → CIdx[↥QW, dseq] := fun β ν =>
    (((0, kOf β ν), β), (ν.1, chartBulkIndicator ν.2))
  let coeffOK : ↥QW → BulkIdx[dseq] → Prop := fun β ν =>
    ((ν.2.card : ℕ) : ZMod 2) = i.2 ∧ (∃ k : ℤ, -2 * k = dOf β ν) ∧
      -(bound β.val (chartBulkOfIndexToM e ν) : ℤ) ≤ kOf β ν
  have existsN : ∀ c : CIdx[↥QW, dseq],
      ∃ m : ℕ, chartIndexWeight wt e bound c < (m : ℝ) * δ := by
    intro c
    obtain ⟨m, hm⟩ := exists_nat_gt (chartIndexWeight wt e bound c / δ)
    refine ⟨m, ?_⟩
    have hmul : chartIndexWeight wt e bound c / δ * δ < (m : ℝ) * δ :=
      mul_lt_mul_of_pos_right hm hδpos
    have hcancel : chartIndexWeight wt e bound c / δ * δ = chartIndexWeight wt e bound c := by
      field_simp [ne_of_gt hδpos]
    linarith
  let stabN : CIdx[↥QW, dseq] → ℕ := fun c => Classical.choose (existsN c)
  have stabN_spec : ∀ c : CIdx[↥QW, dseq],
      chartIndexWeight wt e bound c < ((stabN c : ℕ) : ℝ) * δ := by
    intro c
    exact Classical.choose_spec (existsN c)
  let stab : CIdx[↥QW, dseq] → ℂ := fun c =>
    chartCoeffHom tgt c (x (stabN c) : ↥tgt.algebra)
  let cCoeff : ↥QW → BulkIdx[dseq] → chartLaur.1 := fun β ν =>
    if coeffOK β ν then stab (cOf β ν) • chartLaurT (kOf β ν) else 0
  have hcCoeff : ∀ β ν,
      cCoeff β ν ∈ chartLaur.grading (i.1 - degC β -
        (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1) := by
    intro β ν
    dsimp only [cCoeff]
    split_ifs with h
    · have hk' : -2 * kOf β ν = i.1 - degC β -
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1 := by
        simpa [dOf] using kOf_spec β ν h.2.1
      have hmem : chartLaurT (kOf β ν) ∈ chartLaur.grading (i.1 - degC β -
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1) := by
        rw [← hk']
        exact chartLaurT_mem_grading (kOf β ν)
      exact Submodule.smul_mem _ _ hmem
    · exact Submodule.zero_mem _
  obtain ⟨y0, hy0⟩ := exists_coneBulkCoefficient tgt hwtfin i.1 cCoeff hcCoeff
  let y : ↥tgt.algebra := (chartAlgEquiv tgt).symm y0
  have hey : chartAlgEquiv tgt y = y0 := (chartAlgEquiv tgt).apply_symm_apply y0
  have hy_allowed : ∀ c, chartCoeffHom tgt c y ≠ 0 →
      c.1.1.1 = 0 ∧
        -(bound c.1.2.val (chartBulkToM e c.2) : ℤ) ≤ c.1.1.2 := by
    intro c hc
    rcases c with ⟨⟨⟨j, k⟩, β⟩, ⟨p, o⟩⟩
    by_cases hsq : ∀ a, o a ≤ 1
    · let ν : BulkIdx[dseq] := (p, o.support)
      have hcoeff := chartCoeffHom_apply_of_le_one tgt (((j, k), β), (p, o)) y hsq
      rw [hcoeff, hey, hy0 β ν] at hc
      by_cases hOK : coeffOK β ν
      · have hcCoeff : cCoeff β ν = stab (cOf β ν) • chartLaurT (kOf β ν) := by
          dsimp only [cCoeff]; rw [if_pos hOK]
        rw [hcCoeff, chartLaurCoeff_smul, chartLaurT_coeff] at hc
        have hjk : j = 0 ∧ k = kOf β ν := by
          by_contra hnot
          rw [if_neg hnot, mul_zero] at hc
          exact hc rfl
        obtain ⟨hj, hk⟩ := hjk
        refine ⟨hj, ?_⟩
        have hb : chartBulkIndicator (o.support) = o := chartBulkIndicator_of_le_one o hsq
        have hToidx : chartBulkOfIndexToM e ν = chartBulkToM e (p, o) := by
          rw [chartBulkOfIndexToM_apply]
          dsimp only [ν]
          rw [hb]
        have hbound := hOK.2.2
        rw [hToidx] at hbound
        have hk' : kOf β ν = k := hk.symm
        rw [hk'] at hbound
        exact hbound
      · have h0c : cCoeff β ν = 0 := by
          dsimp only [cCoeff]; rw [if_neg hOK]
        rw [h0c, chartLaurCoeff_zero] at hc
        exact absurd rfl hc
    · exact absurd (chartCoeffHom_apply_of_not_le_one tgt _ y hsq) hc
  have hySub : y ∈ chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup := by
    exact (chartSubalgebra_mem_iff_complete (tgt := tgt) (degC := degC) e bound hb0 hsup y).mpr
      (fun c hc => (chartAllowed_mem_iff (degC := degC) e bound hb0 hsup c).mpr
        (hy_allowed c hc))
  have hyChart : ∀ c, chartCoeffHom tgt c y ≠ 0 → chartIndexDegree degC c = i := by
    intro c hc
    rcases c with ⟨⟨⟨j, k⟩, β⟩, ⟨p, o⟩⟩
    by_cases hsq : ∀ a, o a ≤ 1
    · let ν : BulkIdx[dseq] := (p, o.support)
      have hcoeff := chartCoeffHom_apply_of_le_one tgt (((j, k), β), (p, o)) y hsq
      rw [hcoeff, hey, hy0 β ν] at hc
      have hOK : coeffOK β ν := by
        by_contra hnot
        have h0c : cCoeff β ν = 0 := by
          dsimp only [cCoeff]; rw [if_neg hnot]
        rw [h0c, chartLaurCoeff_zero] at hc
        exact hc rfl
      have hcCoeff : cCoeff β ν = stab (cOf β ν) • chartLaurT (kOf β ν) := by
        dsimp only [cCoeff]; rw [if_pos hOK]
      rw [hcCoeff, chartLaurCoeff_smul, chartLaurT_coeff] at hc
      have hjk : j = 0 ∧ k = kOf β ν := by
        by_contra hnot
        rw [if_neg hnot, mul_zero] at hc
        exact hc rfl
      obtain ⟨hj, hk⟩ := hjk
      have hkOfspec := kOf_spec β ν hOK.2.1
      have hdeg1 : 2 * (j : ℤ) - 2 * k + degC β +
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq (p, o.support)).1 = i.1 := by
        rw [hj, hk]
        dsimp only [ν]
        have hk' := hkOfspec
        dsimp only [dOf, ν] at hk'
        have h0 : 2 * ((0 : ℕ) : ℤ) = 0 := by norm_num
        rw [h0]
        linarith
      have hdeg2 : ((o.support.card : ℕ) : ZMod 2) = i.2 := by
        simpa [ν] using hOK.1
      rw [chartIndexDegree_apply]
      exact Prod.ext hdeg1 hdeg2
    · exact absurd (chartCoeffHom_apply_of_not_le_one tgt _ y hsq) hc
  have hyGrade : y ∈ (chartAmbientStructure tgt).1 i := by
    let z : ↥tgt.algebra :=
      ((DirectSum.decompose (chartAmbientStructure tgt).1 y i :
        (chartAmbientStructure tgt).1 i) : ↥tgt.algebra)
    have hzmem : z ∈ (chartAmbientStructure tgt).1 i := SetLike.coe_mem _
    have hzy : y = z := by
      have hsep : ∀ c, chartCoeffHom tgt c (y - z) = 0 := by
        intro c
        rw [map_sub]
        by_cases hdeg : chartIndexDegree degC c = i
        · have hcomp := chartCoeffHom_decompose_single (tgt := tgt) (degC := degC)
            (𝒢 := (chartAmbientStructure tgt).1)
            (𝒜 := (chartAmbientStructure tgt).2.2.2.1)
            (F := (chartAmbientStructure tgt).2.2.2.2.2)
            (hActual := chartAmbientStructure_actual tgt) y c
          have hzcoeff : chartCoeffHom tgt c z =
              chartCoeffHom tgt c
                ((DirectSum.decompose (chartAmbientStructure tgt).1 y
                  (chartIndexDegree degC c) :
                  (chartAmbientStructure tgt).1 (chartIndexDegree degC c)) : ↥tgt.algebra) := by
            dsimp only [z]
            rw [hdeg]
          rw [hcomp, hzcoeff, sub_self]
        · have hy0' : chartCoeffHom tgt c y = 0 := by
            by_contra hne
            exact hdeg (hyChart c hne)
          have hz0 : chartCoeffHom tgt c z = 0 :=
            chartCoeffHom_eq_zero_of_mem_grading_ne (tgt := tgt) (degC := degC)
              (𝒢 := (chartAmbientStructure tgt).1)
              (𝒜 := (chartAmbientStructure tgt).2.2.2.1)
              (F := (chartAmbientStructure tgt).2.2.2.2.2)
              (hActual := chartAmbientStructure_actual tgt)
              (c := c) (y := z) hzmem hdeg
          rw [hy0', hz0, sub_self]
      have h0 := chartCoeffHom_separation (tgt := tgt) (y - z) hsep
      exact sub_eq_zero.mp h0
    rw [hzy]
    exact hzmem
  have hstable : ∀ (c : CIdx[↥QW, dseq]) (a b : ℕ),
      chartIndexWeight wt e bound c < (a : ℝ) * δ →
      chartIndexWeight wt e bound c < (b : ℝ) * δ →
      chartCoeffHom tgt c (x a : ↥tgt.algebra) =
        chartCoeffHom tgt c (x b : ↥tgt.algebra) := by
    intro c a b ha hb
    have hpair : ∀ {u v : ℕ}, u ≤ v →
        chartIndexWeight wt e bound c < (u : ℝ) * δ →
        chartCoeffHom tgt c (x v : ↥tgt.algebra) =
          chartCoeffHom tgt c (x u : ↥tgt.algebra) := by
      intro u v huv hu
      have hdiff : x v - x u ∈ I u := by
        induction v, huv using Nat.le_induction with
        | base => simp
        | succ v huv ih =>
            have hstep : x (v + 1) - x v ∈ I v := hxstep v
            have hstep' : x (v + 1) - x v ∈ I u := hanti huv hstep
            have hsum : x (v + 1) - x u = (x (v + 1) - x v) + (x v - x u) := by abel
            rw [hsum]
            exact (I u).add_mem hstep' ih
      by_contra hne
      have hcoeffne : chartCoeffHom tgt c
          (((x v - x u : ↥(chartSubalgebra (tgt := tgt) (degC := degC)
            e bound hb0 hsup)) : ↥tgt.algebra)) ≠ 0 := by
        intro h0
        apply hne
        have hcoe : (((x v - x u : ↥(chartSubalgebra (tgt := tgt) (degC := degC)
            e bound hb0 hsup)) : ↥tgt.algebra)) =
            (x v : ↥tgt.algebra) - (x u : ↥tgt.algebra) := rfl
        have hsub0 : chartCoeffHom tgt c (x v : ↥tgt.algebra) -
            chartCoeffHom tgt c (x u : ↥tgt.algebra) = 0 := by
          rw [← map_sub]
          rw [← hcoe]
          exact h0
        exact sub_eq_zero.mp hsub0
      have hw := (hI u (x v - x u)).mp hdiff c hcoeffne
      linarith
    rcases le_total a b with hab | hba
    · exact (hpair hab ha).symm
    · exact hpair hba hb
  have hy_grade_coeff : ∀ c, c ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup →
      chartIndexDegree degC c = i → chartCoeffHom tgt c y = stab c := by
    intro c hcAl hcDeg
    rcases c with ⟨⟨⟨j, k⟩, β⟩, ⟨p, o⟩⟩
    by_cases hsq : ∀ a, o a ≤ 1
    · let ν : BulkIdx[dseq] := (p, o.support)
      have hAl := (chartAllowed_mem_iff (degC := degC) e bound hb0 hsup
        (((j, k), β), (p, o))).mp hcAl
      obtain ⟨hj0, hkbound⟩ := hAl
      have hj : j = 0 := hj0
      have hdeg1 : 2 * (j : ℤ) - 2 * k + degC β +
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq (p, o.support)).1 = i.1 := by
        have h := congrArg Prod.fst hcDeg
        rw [chartIndexDegree_apply] at h
        exact h
      have hdeg2 : ((o.support.card : ℕ) : ZMod 2) = i.2 := by
        have h := congrArg Prod.snd hcDeg
        rw [chartIndexDegree_apply] at h
        exact h
      have hkx : -2 * k = dOf β ν := by
        dsimp only [dOf, ν]
        have h' := hdeg1
        rw [hj] at h'
        simp only [Nat.cast_zero, mul_zero] at h'
        linarith
      have hex : ∃ k : ℤ, -2 * k = dOf β ν := ⟨k, hkx⟩
      have hkOf : kOf β ν = k := by
        have hspec := kOf_spec β ν hex
        linarith
      have hb : chartBulkIndicator (o.support) = o := chartBulkIndicator_of_le_one o hsq
      have hToidx : chartBulkOfIndexToM e ν = chartBulkToM e (p, o) := by
        rw [chartBulkOfIndexToM_apply]
        dsimp only [ν]
        rw [hb]
      have hbound' : -(bound β.val (chartBulkOfIndexToM e ν) : ℤ) ≤ kOf β ν := by
        rw [hToidx, hkOf]
        exact hkbound
      have hOK : coeffOK β ν := by
        refine ⟨?_, hex, hbound'⟩
        simpa [ν] using hdeg2
      have hcOf : cOf β ν = (((j, k), β), (p, o)) := by
        refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ ?_
          · refine Prod.ext ?_ ?_
            · exact hj.symm
            · exact hkOf
          · rfl
        · refine Prod.ext ?_ ?_
          · rfl
          · exact hb
      have hcoeff := chartCoeffHom_apply_of_le_one tgt (((j, k), β), (p, o)) y hsq
      rw [hcoeff, hey, hy0 β ν]
      have hcCoeff : cCoeff β ν = stab (cOf β ν) • chartLaurT (kOf β ν) := by
        dsimp only [cCoeff]; rw [if_pos hOK]
      rw [hcCoeff, chartLaurCoeff_smul, chartLaurT_coeff]
      have hif : j = 0 ∧ k = kOf β ν := ⟨hj, hkOf.symm⟩
      rw [if_pos hif, mul_one, hcOf]
    · rw [chartCoeffHom_apply_of_not_le_one tgt _ y hsq]
      dsimp only [stab]
      rw [chartCoeffHom_apply_of_not_le_one tgt
        (((j, k), β), (p, o)) (x (stabN (((j, k), β), (p, o))) : ↥tgt.algebra) hsq]
  let yR : ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup) := ⟨y, hySub⟩
  have hyRmem : yR ∈ chartSubalgebraGrading (tgt := tgt) (degC := degC)
      e bound hb0 hsup i := by
    rw [mem_chartSubalgebraGrading_iff (tgt := tgt) (degC := degC) e bound hb0 hsup yR i]
    exact hyGrade
  have hy_final : ∀ n, yR - x n ∈ I n := by
    intro n
    apply (hI n (yR - x n)).mpr
    intro c hcne
    by_contra hnot
    have hlt : chartIndexWeight wt e bound c < (n : ℝ) * δ := not_le.mp hnot
    have hsub : chartCoeffHom tgt c
        (((yR - x n : ↥(chartSubalgebra (tgt := tgt) (degC := degC)
          e bound hb0 hsup)) : ↥tgt.algebra)) =
        chartCoeffHom tgt c (yR : ↥tgt.algebra) -
          chartCoeffHom tgt c (x n : ↥tgt.algebra) := by
      have hcoe : (((yR - x n : ↥(chartSubalgebra (tgt := tgt) (degC := degC)
          e bound hb0 hsup)) : ↥tgt.algebra)) =
          (yR : ↥tgt.algebra) - (x n : ↥tgt.algebra) := rfl
      rw [hcoe, map_sub]
    have hne' : chartCoeffHom tgt c (yR : ↥tgt.algebra) ≠ 0 ∨
        chartCoeffHom tgt c (x n : ↥tgt.algebra) ≠ 0 := by
      by_contra h
      push_neg at h
      apply hcne
      rw [hsub, h.1, h.2, sub_self]
    have hcAl : c ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup := by
      rcases hne' with h | h
      · exact (chartSubalgebra_mem_iff_complete (tgt := tgt) (degC := degC) e bound hb0 hsup
          y).mp hySub c h
      · exact (chartSubalgebra_mem_iff_complete (tgt := tgt) (degC := degC) e bound hb0 hsup
          (x n : ↥tgt.algebra)).mp (x n).2 c h
    have hcDeg : chartIndexDegree degC c = i := by
      rcases hne' with h | h
      · exact hyChart c (by simpa [yR] using h)
      · by_contra hdeg
        exact h (chartCoeffHom_eq_zero_of_mem_grading_ne (tgt := tgt) (degC := degC)
          (𝒢 := (chartAmbientStructure tgt).1)
          (𝒜 := (chartAmbientStructure tgt).2.2.2.1)
          (F := (chartAmbientStructure tgt).2.2.2.2.2)
          (hActual := chartAmbientStructure_actual tgt)
          (c := c) (y := (x n : ↥tgt.algebra)) (hxgrade n) hdeg)
    have hyn : chartCoeffHom tgt c (yR : ↥tgt.algebra) = stab c := by
      simpa [yR] using hy_grade_coeff c hcAl hcDeg
    have hNy : chartIndexWeight wt e bound c < ((stabN c : ℕ) : ℝ) * δ := stabN_spec c
    have hxn : chartCoeffHom tgt c (x n : ↥tgt.algebra) = stab c :=
      hstable c n (stabN c) hlt hNy
    have hzero : chartCoeffHom tgt c
        (((yR - x n : ↥(chartSubalgebra (tgt := tgt) (degC := degC)
          e bound hb0 hsup)) : ↥tgt.algebra)) = 0 := by
      rw [hsub, hyn, hxn, sub_self]
    exact hcne hzero
  exact ⟨yR, hyRmem, hy_final⟩

/-- Under the ideal-filtration hypotheses, the chart subalgebra carries a Hausdorff ring topology
with the ideals as a neighborhood basis, every graded piece is complete, and `I 1` is
topologically nilpotent. -/
theorem exists_chartSubalgebra_uniformity
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite)
    (δ : ℝ) (hδpos : 0 < δ)
    (I : ℕ → Ideal ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup))
    (hI : ∀ n (x : ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)),
      x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
        (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hI2 : ∀ n, (I n).IsTwoSided) (hanti : Antitone I)
    (hmul : ∀ m n, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n))
    (hinf : ∀ x, (∀ n, x ∈ I n) → x = 0) :
    let R := ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)
    ∃ U : UniformSpace R, IsUniformAddGroup R ∧ IsTopologicalRing R ∧ T2Space R ∧
      (𝓝 (0 : R)).HasBasis (fun _ => True) (fun n => (I n : Set R)) ∧
      (∀ i, IsComplete (chartSubalgebraGrading (tgt := tgt) (degC := degC)
        e bound hb0 hsup i : Set R)) ∧
      ∀ x ∈ I 1, IsTopologicallyNilpotent x := by
  classical
  have hcomp : ∀ (i : ℤ × ZMod 2)
      (y : ℕ → ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)),
      (∀ n, y n ∈ chartSubalgebraGrading (tgt := tgt) (degC := degC)
        e bound hb0 hsup i) →
      (∀ n, y (n + 1) - y n ∈ I n) →
      ∃ z ∈ chartSubalgebraGrading (tgt := tgt) (degC := degC)
        e bound hb0 hsup i, ∀ n, z - y n ∈ I n := by
    intro i y hy hy'
    exact exists_chartSubalgebra_limit tgt e bound hb0 hsup hwtfin δ hδpos I hI i y hy hy'
  letI : ∀ n, (I n).IsTwoSided := hI2
  exact HodgeAtoms.exists_ringUniformity_of_ideal_filtration
    (chartSubalgebraGrading (tgt := tgt) (degC := degC) e bound hb0 hsup)
    I hanti hmul hinf hcomp

end HodgeAtoms
