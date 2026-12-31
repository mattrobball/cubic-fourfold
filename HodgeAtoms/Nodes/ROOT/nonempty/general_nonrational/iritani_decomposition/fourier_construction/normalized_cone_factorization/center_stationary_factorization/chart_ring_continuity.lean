module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.homogeneous_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api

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

/-- For a fixed degree and filtration level, an element of the ideal cut off by a large weight
maps to zero in every degree-w component at that level. -/
theorem exists_chartSubalgebra_level_projection_zero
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
    (w : ℤ) (Nn : ℕ) :
    ∃ M : ℕ, ∀ x : ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup),
      x ∈ I M →
      (tgt.quotData.quotientTower w).limπ Nn
        (degreewiseCompletionComponent tgt.quotData
          (chartAlgEquiv tgt (x : ↥tgt.algebra)) w) = 0 := by
  classical
  let _ : GradedRing (chartAmbientStructure tgt).1 := (chartAmbientStructure tgt).2.1
  have hActual := (isActualConeBulkStructure_iff tgt (chartAlgEquiv tgt) _ _ _).mp
    (chartAmbientStructure_actual tgt)
  let q := tgt.quotData
  let βs : Finset ↥QW := (hwtfin ((Nn + 1 : ℕ) : ℝ)).toFinset
  let νs : Finset BulkIdx[dseq] :=
    (HodgeAtoms.gradedNovikovBulkSurvives_finite dseq Nn).toFinset
  let dOfW : ↥QW → BulkIdx[dseq] → ℤ := fun β ν =>
    w - degC β - (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1
  let kOfW : ↥QW → BulkIdx[dseq] → ℤ := fun β ν =>
    if h : ∃ k : ℤ, -2 * k = dOfW β ν then Classical.choose h else 0
  have kOfW_spec : ∀ (β : ↥QW) (ν : BulkIdx[dseq]),
      (∃ k : ℤ, -2 * k = dOfW β ν) → -2 * kOfW β ν = dOfW β ν := by
    intro β ν h
    dsimp only [kOfW]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let cOfW : ↥QW → BulkIdx[dseq] → CIdx[↥QW, dseq] := fun β ν =>
    (((0, kOfW β ν), β), (ν.1, chartBulkIndicator ν.2))
  let wgtW : ↥QW → BulkIdx[dseq] → ℝ := fun β ν =>
    chartIndexWeight wt e bound (cOfW β ν)
  let Bsum : ℝ := (βs ×ˢ νs).sum fun p => |wgtW p.1 p.2|
  have existsM : ∃ M : ℕ, Bsum < (M : ℝ) * δ := by
    obtain ⟨M, hM⟩ := exists_nat_gt (Bsum / δ)
    refine ⟨M, ?_⟩
    exact (div_lt_iff₀ hδpos).mp hM
  let M : ℕ := Classical.choose existsM
  have hMbound : Bsum < (M : ℝ) * δ := Classical.choose_spec existsM
  have hwgt_le : ∀ (β : ↥QW) (ν : BulkIdx[dseq]), β ∈ βs → ν ∈ νs →
      wgtW β ν ≤ Bsum := by
    intro β ν hβ hν
    have hmem : (β, ν) ∈ βs ×ˢ νs := Finset.mem_product.mpr ⟨hβ, hν⟩
    have h1 : |wgtW β ν| ≤ Bsum := by
      have := Finset.single_le_sum (f := fun p : ↥QW × BulkIdx[dseq] => |wgtW p.1 p.2|)
        (fun p _ => abs_nonneg (wgtW p.1 p.2)) hmem
      simpa only [Bsum] using this
    exact le_trans (le_abs_self (wgtW β ν)) h1
  refine ⟨M, ?_⟩
  intro x hxM
  -- The component vanishing for one degree and parity.
  have component_zero : ∀ (p : ZMod 2), x ∈ I M →
      (q.quotientTower w).limπ Nn
        (degreewiseCompletionComponent tgt.quotData
          (chartAlgEquiv tgt
            ((DirectSum.decompose (chartAmbientStructure tgt).1
              (x : ↥tgt.algebra) (w, p) :
              (chartAmbientStructure tgt).1 (w, p)) : ↥tgt.algebra)) w) = 0 := by
    intro p hxM'
    let xj : ↥tgt.algebra :=
      ((DirectSum.decompose (chartAmbientStructure tgt).1
        (x : ↥tgt.algebra) (w, p) :
        (chartAmbientStructure tgt).1 (w, p)) : ↥tgt.algebra)
    have hxj_mem : xj ∈ (chartAmbientStructure tgt).1 (w, p) := SetLike.coe_mem _
    have hxj_coeff : ∀ c, chartIndexDegree degC c = (w, p) →
        chartCoeffHom tgt c xj = chartCoeffHom tgt c (x : ↥tgt.algebra) := by
      intro c hc
      have hcomp := chartCoeffHom_decompose_single (tgt := tgt) (degC := degC)
        (𝒢 := (chartAmbientStructure tgt).1)
        (𝒜 := (chartAmbientStructure tgt).2.2.2.1)
        (F := (chartAmbientStructure tgt).2.2.2.2.2)
        (hActual := chartAmbientStructure_actual tgt) (x : ↥tgt.algebra) c
      have hxj_eq : chartCoeffHom tgt c xj =
          chartCoeffHom tgt c
            ((DirectSum.decompose (chartAmbientStructure tgt).1 (x : ↥tgt.algebra)
              (chartIndexDegree degC c) :
              (chartAmbientStructure tgt).1 (chartIndexDegree degC c)) : ↥tgt.algebra) := by
        dsimp only [xj]
        rw [hc]
      rw [hxj_eq, ← hcomp]
    have hcoef_zero : ∀ (β : ↥QW) (ν : BulkIdx[dseq]), β ∈ βs → ν ∈ νs →
        coneBulkCoefficient tgt β ν (chartAlgEquiv tgt xj) = 0 := by
      intro β ν hβ hν
      apply LaurentCompletionPresentation.eq_zero_of_coefficient chartLaur.presentation
      intro j k
      let b : CBulk[dseq] := (ν.1, chartBulkIndicator ν.2)
      let c : CIdx[↥QW, dseq] := (((j, k), β), b)
      have hsq : ∀ a, b.2 a ≤ 1 := chartBulkIndicator_le_one ν.2
      have hsupp : b.2.support = ν.2 := chartBulkIndicator_support ν.2
      have hcoeff_eq : chartCoeffHom tgt c xj =
          chartLaur.presentation.coefficient j k
            (coneBulkCoefficient tgt β ν (chartAlgEquiv tgt xj)) := by
        rw [chartCoeffHom_apply_of_le_one tgt c xj hsq, chartLaurCoeff_apply]
        dsimp only [c]
        rw [hsupp]
      by_contra hn
      have hne : chartCoeffHom tgt c xj ≠ 0 := fun he => hn (hcoeff_eq.symm.trans he)
      have hdeg : chartIndexDegree degC c = (w, p) := by
        by_contra hd
        exact hne (chartCoeffHom_eq_zero_of_mem_grading_ne tgt
          (chartAmbientStructure_actual tgt) hxj_mem hd)
      rw [hxj_coeff c hdeg] at hne
      have hAl := (mem_chartSubalgebra_iff tgt e bound hb0 hsup _).mp x.2 c hne
      have hj : j = 0 := ((chartAllowed_mem_iff (degC := degC) e bound hb0 hsup c).mp hAl).1
      have hk : -2 * k = dOfW β ν := by
        have hmem := coneBulkCoefficient_mem_of_degree tgt w (chartAlgEquiv tgt xj)
          ((hActual.1 w p xj).mp hxj_mem).1 β ν
        let z : chartLaur.grading (dOfW β ν) :=
          ⟨coneBulkCoefficient tgt β ν (chartAlgEquiv tgt xj), hmem⟩
        by_contra hd
        have hneq : dOfW β ν ≠ (j : ℤ) * 2 + k * (-2) := by
          rw [hj, Nat.cast_zero]
          omega
        have hz := chartLaur.presentation.coefficient_eq_zero j k (dOfW β ν)
          ((chartLaur.presentation.degreeEquiv (dOfW β ν)).symm z) hneq
        apply hn
        simpa [z] using hz
      have hk' : kOfW β ν = k := by
        have := kOfW_spec β ν ⟨k, hk⟩
        omega
      have hc : c = cOfW β ν := by simp only [c, cOfW, b, hj, hk']
      have hlow := (hI M x).mp hxM' c hne
      rw [hc] at hlow
      exact (not_le_of_gt hMbound) (hlow.trans (hwgt_le β ν hβ hν))
    -- Index the linear tests only by the pairs that survive at this level.
    let U := {i : ↥QW × BulkIdx[dseq] // i.1 ∈ βs ∧ i.2 ∈ νs}
    let L := fun i : U => coneBulkCoefficientLevel wt i.val.1 i.val.2
    let f := fun i : U =>
      coneTensorCoefficient (R := ℂ) (S := chartLaur.1) (M := ↥QW) dseq i.val.1 i.val.2
    refine degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero q (L := L) f
      (fun i => coneTensorCoefficient_eq_zero_of_mem tgt i.val.1 i.val.2)
      Nn ?_ (chartAlgEquiv tgt xj) ?_ w
    · intro a ha
      refine mem_level_of_coneTensorCoefficient_eq_zero tgt Nn a ?_
      intro β ν hβ hν
      have hb : β ∈ βs := (hwtfin _).mem_toFinset.mpr hβ
      have hv : ν ∈ νs := (gradedNovikovBulkSurvives_finite dseq Nn).mem_toFinset.mpr
        ((gradedNovikovBulkSurvives_iff dseq Nn ν).mpr hν)
      exact ha ⟨(β, ν), hb, hv⟩ (coneBulkCoefficientLevel_le_of_surviving β ν Nn hβ hν)
    · intro i _
      exact (coneBulkCoefficient_eq_levelLift tgt i.val.1 i.val.2
        (chartAlgEquiv tgt xj)).symm.trans (hcoef_zero _ _ i.property.1 i.property.2)
  -- Decompose x into its homogeneous ambient components and sum the degree-w terms.
  let P := AddMonoidHom.mk'
    (fun y : ↥tgt.algebra => (q.quotientTower w).limπ Nn
      (degreewiseCompletionComponent q (chartAlgEquiv tgt y) w))
    (by
      intro a b
      rw [map_add, degreewiseCompletionComponent_add, map_add])
  change P (x : ↥tgt.algebra) = 0
  rw [← DirectSum.sum_support_decompose (chartAmbientStructure tgt).1 (x : ↥tgt.algebra),
    map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨v, p⟩ _
  by_cases h : v = w
  · subst v
    exact component_zero p hxM
  · let y := DirectSum.decompose (chartAmbientStructure tgt).1 (x : ↥tgt.algebra) (v, p)
    have hz := ((hActual.1 v p y.val).mp y.property).1 w (Ne.symm h)
    change (tgt.quotData.quotientTower w).limπ Nn
      (degreewiseCompletionComponent tgt.quotData (chartAlgEquiv tgt y.val) w) = 0
    rw [hz, map_zero]

end HodgeAtoms
