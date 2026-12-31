module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.support_filtration

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]

/-- The coefficient extractor vanishes on the unit except at the zero index. -/
theorem chartCoeffHom_one_eq_zero
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ}
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (i : CIdx[↥QW, dseq])
    (hne : chartCoeffHom tgt i (1 : ↥tgt.algebra) ≠ 0) : i = 0 := by
  classical
  rcases i with ⟨⟨⟨j, k⟩, β⟩, ⟨p, o⟩⟩
  by_cases hsq : ∀ a, o a ≤ 1
  · rw [chartCoeffHom_apply_of_le_one tgt (((j, k), β), (p, o))
      (1 : ↥tgt.algebra) hsq] at hne
    have hAlgOne : chartAlgEquiv tgt (1 : ↥tgt.algebra) = 1 :=
      (chartAlgEquiv tgt).map_one
    rw [hAlgOne, coneBulkCoefficient_one_eq_ite] at hne
    by_cases hcond : β = 0 ∧ (p, o.support) = (0, ∅)
    · rw [ite_eq_left hcond] at hne
      obtain ⟨hβ0, hpo⟩ := hcond
      have hp0 : p = 0 := congrArg Prod.fst hpo
      have hsupp0 : o.support = ∅ := congrArg Prod.snd hpo
      have ho0 : o = 0 := by
        ext a
        by_cases ha : a ∈ o.support
        · rw [hsupp0] at ha; simp at ha
        · exact Finsupp.notMem_support_iff.mp ha
      have hjk : j = 0 ∧ k = 0 := by
        by_contra hjk
        rw [chartLaurCoeff_one, ite_eq_right hjk] at hne
        exact hne rfl
      obtain ⟨hj0, hk0⟩ := hjk
      refine Prod.ext ?_ ?_
      · refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ ?_
          · exact hj0
          · exact hk0
        · exact hβ0
      · refine Prod.ext ?_ ?_
        · exact hp0
        · exact ho0
    · rw [ite_eq_right hcond, chartLaurCoeff_zero] at hne
      exfalso
      exact hne rfl
  · exfalso
    exact hne (chartCoeffHom_apply_of_not_le_one tgt (((j, k), β), (p, o))
      (1 : ↥tgt.algebra) hsq)

/-- The additive subring of the cone-bulk completion whose coefficients are free of `z` and
whose pole orders are bounded below by the superadditive bound, together with its ideal
filtration by the chart weight. -/
theorem exists_chartSubring
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (hwtpos : ∀ q : ↥QW, q ≠ 0 → 0 < wt q)
    (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite) :
    ∃ (R' : Subring ↥tgt.algebra) (I : ℕ → Ideal R'),
      (∀ x, x ∈ R' ↔ ∀ i, chartCoeffHom tgt i x ≠ 0 →
        i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup) ∧
      (∀ n (x : R'), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
        (n : ℝ) ≤ chartIndexWeight wt e bound i) ∧
      (∀ n, (I n).IsTwoSided) ∧ Antitone I ∧ I 0 = ⊤ ∧
      (∀ m n, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n)) ∧
      ∀ x, (∀ n, x ∈ I n) → x = 0 := by
  classical
  obtain ⟨hV0, hVadd, -, -⟩ :=
    chartWeight_properties (dseq := dseq) e bound hb0 hsup wt hwtpos hwtfin
  have hinj : ∀ x : ↥tgt.algebra,
      (∀ i, chartCoeffHom tgt i x = 0) → x = 0 := by
    intro x hx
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
      have hsupp : (chartBulkIndicator ν.2).support = ν.2 :=
        chartBulkIndicator_support ν.2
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
  have hone : ∀ i : CIdx[↥QW, dseq],
      chartCoeffHom tgt i (1 : ↥tgt.algebra) ≠ 0 → i = 0 :=
    fun i hne => chartCoeffHom_one_eq_zero tgt i hne
  have hmul : ∀ (x y : ↥tgt.algebra) (i : CIdx[↥QW, dseq]),
      chartCoeffHom tgt i (x * y) ≠ 0 →
        ∃ a b, a + b = i ∧ chartCoeffHom tgt a x ≠ 0 ∧
          chartCoeffHom tgt b y ≠ 0 :=
    fun x y i hne => chartCoeffHom_mul_support tgt x y i hne
  let Al : AddSubmonoid (CIdx[↥QW, dseq]) :=
    chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup
  obtain ⟨R', I, hR', hI, hI2, hIanti, hI0, hImul, hIinf⟩ :=
    HodgeAtoms.exists_subring_ideal_filtration_of_support
      (R := ↥tgt.algebra) (ι := CIdx[↥QW, dseq]) (K := ℂ)
      (fun i => chartCoeffHom tgt i) hinj hone hmul Al
      (chartIndexWeight wt e bound) hV0 hVadd
  exact ⟨R', I, hR', hI, hI2, hIanti, hI0, hImul, hIinf⟩

end HodgeAtoms
