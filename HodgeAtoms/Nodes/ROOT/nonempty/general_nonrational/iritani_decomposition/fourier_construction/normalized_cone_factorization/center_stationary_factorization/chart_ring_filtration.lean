module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.support_filtration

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

/-- The chart subalgebra carries a decreasing multiplicative filtration by two-sided ideals,
cutting off chart weights below `n * δ` for a positive lower bound `δ` of the chart weight away
from zero, with zero intersection and finite sublevel sets. -/
theorem exists_chartSubalgebra_filtration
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
    ∃ (δ : ℝ) (_ : 0 < δ)
      (I : ℕ → Ideal ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)),
      (∀ i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup,
        i ≠ 0 → δ ≤ chartIndexWeight wt e bound i) ∧
      (∀ n (x : ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)),
        x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
          (n : ℝ) * δ ≤ chartIndexWeight wt e bound i) ∧
      (∀ n, (I n).IsTwoSided) ∧ Antitone I ∧ I 0 = ⊤ ∧
      (∀ m n, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n)) ∧
      (∀ x, (∀ n, x ∈ I n) → x = 0) ∧
      (∀ B : ℝ, {i : CIdx[↥QW, dseq] |
        i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup ∧
          chartIndexWeight wt e bound i < B}.Finite) := by
  classical
  let Al : AddSubmonoid (CIdx[↥QW, dseq]) :=
    chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup
  obtain ⟨hV0_raw, hVadd_raw, hδexists, hfin_raw⟩ :=
    chartWeight_properties (dseq := dseq) (QW := QW) e bound hb0 hsup wt hwtpos hwtfin
  obtain ⟨δ, hδpos, hδlower⟩ := hδexists
  have hV0 : ∀ i ∈ Al, 0 ≤ chartIndexWeight wt e bound i := by
    intro i hi
    exact hV0_raw i ((chartAllowed_mem_iff (degC := 0) e bound hb0 hsup i).mpr
      ((chartAllowed_mem_iff (degC := degC) e bound hb0 hsup i).mp hi))
  have hVadd : ∀ i ∈ Al, ∀ j ∈ Al,
      chartIndexWeight wt e bound i + chartIndexWeight wt e bound j ≤
        chartIndexWeight wt e bound (i + j) := by
    intro i hi j hj
    exact hVadd_raw i ((chartAllowed_mem_iff (degC := 0) e bound hb0 hsup i).mpr
      ((chartAllowed_mem_iff (degC := degC) e bound hb0 hsup i).mp hi))
      j ((chartAllowed_mem_iff (degC := 0) e bound hb0 hsup j).mpr
        ((chartAllowed_mem_iff (degC := degC) e bound hb0 hsup j).mp hj))
  have hδle : ∀ i ∈ Al, i ≠ 0 → δ ≤ chartIndexWeight wt e bound i := by
    intro i hi hne
    exact hδlower i ((chartAllowed_mem_iff (degC := 0) e bound hb0 hsup i).mpr
      ((chartAllowed_mem_iff (degC := degC) e bound hb0 hsup i).mp hi)) hne
  have hfin : ∀ B : ℝ, {i : CIdx[↥QW, dseq] |
      i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite := by
    intro B
    refine (hfin_raw B).subset ?_
    intro i hi
    exact ⟨(chartAllowed_mem_iff (degC := 0) e bound hb0 hsup i).mpr
      ((chartAllowed_mem_iff (degC := degC) e bound hb0 hsup i).mp hi.1), hi.2⟩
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
  have hV0' : ∀ i ∈ Al, 0 ≤ chartIndexWeight wt e bound i / δ := by
    intro i hi
    exact div_nonneg (hV0 i hi) hδpos.le
  have hVadd' : ∀ i ∈ Al, ∀ j ∈ Al,
      chartIndexWeight wt e bound i / δ + chartIndexWeight wt e bound j / δ ≤
        chartIndexWeight wt e bound (i + j) / δ := by
    intro i hi j hj
    have hle := hVadd i hi j hj
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle hδpos.le
  obtain ⟨R', J, hR', hJ, hJ2, hJanti, hJ0, hJmul, hJinf⟩ :=
    HodgeAtoms.exists_subring_ideal_filtration_of_support
      (R := ↥tgt.algebra) (ι := CIdx[↥QW, dseq]) (K := ℂ)
      (fun i => chartCoeffHom tgt i) hinj hone hmul Al
      (fun i : CIdx[↥QW, dseq] => chartIndexWeight wt e bound i / δ) hV0' hVadd'
  let R := ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)
  let toR' : R →+* R' :=
    { toFun := fun x =>
        ⟨(x : ↥tgt.algebra), (hR' (x : ↥tgt.algebra)).mpr
          (fun i hi =>
            (mem_chartSubalgebra_iff (tgt := tgt) (degC := degC) e bound hb0 hsup
              (x : ↥tgt.algebra)).mp x.2 i hi)⟩
      map_one' := by apply Subtype.ext; rfl
      map_mul' := by intro x y; apply Subtype.ext; rfl
      map_zero' := by apply Subtype.ext; rfl
      map_add' := by intro x y; apply Subtype.ext; rfl }
  let I : ℕ → Ideal R := fun n => (J n).comap toR'
  have hI : ∀ n (x : R), x ∈ I n ↔
      ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
        (n : ℝ) * δ ≤ chartIndexWeight wt e bound i := by
    intro n x
    change toR' x ∈ J n ↔ _
    rw [hJ n (toR' x)]
    constructor
    · intro h i hi
      have h' : (n : ℝ) ≤ chartIndexWeight wt e bound i / δ :=
        h i (by simpa [toR'] using hi)
      exact (le_div_iff₀ hδpos).mp h'
    · intro h i hi
      have hi' : chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 := by
        simpa [toR'] using hi
      exact (le_div_iff₀ hδpos).mpr (h i hi')
  have hI2 : ∀ n, (I n).IsTwoSided := by
    intro n
    rw [Ideal.isTwoSided_iff]
    intro a b ha
    change toR' (a * b) ∈ J n
    rw [map_mul]
    exact (hJ2 n).mul_mem_of_left (toR' b) ha
  have hIanti : Antitone I := by
    intro m n hmn x hx
    have hx' : toR' x ∈ J n := hx
    exact hJanti hmn hx'
  have hI0 : I 0 = ⊤ := by
    apply le_antisymm
    · intro x _
      trivial
    · intro x _
      change toR' x ∈ J 0
      rw [hJ0]
      trivial
  have hImul : ∀ m n, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n) := by
    intro m n x hx y hy
    change toR' (x * y) ∈ J (m + n)
    rw [map_mul]
    exact hJmul m n (toR' x) hx (toR' y) hy
  have hIinf : ∀ x, (∀ n, x ∈ I n) → x = 0 := by
    intro x hx
    have hx' : ∀ n, toR' x ∈ J n := fun n => hx n
    have hzero : toR' x = 0 := hJinf (toR' x) hx'
    apply Subtype.ext
    have hval := congrArg (fun y : R' => (y : ↥tgt.algebra)) hzero
    simpa [toR'] using hval
  exact ⟨δ, hδpos, I, hδle, hI, hI2, hIanti, hI0, hImul, hIinf, hfin⟩

end HodgeAtoms
