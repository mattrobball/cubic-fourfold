module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_subring
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

public noncomputable section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]

/-- The integer and mod-two degree of a chart index. -/
noncomputable def chartIndexDegree
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} (degC : ↥QW →+ ℤ)
    {dseq : Pos → ℕ} (c : CIdx[↥QW, dseq]) : ℤ × ZMod 2 :=
  (2 * (c.1.1.1 : ℤ) - 2 * c.1.1.2 + degC c.1.2 +
    (CountableSuperPolynomialAlgebra.monomialBidegree dseq
      (c.2.1, c.2.2.support)).1,
   ((c.2.2.support).card : ZMod 2))

/-- A homogeneous element in a cone-bulk grading has no chart coefficient at an index of a
different bidegree. -/
theorem chartCoeffHom_eq_zero_of_mem_grading_ne
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    {𝒢 : ℤ × ZMod 2 → Submodule ℂ ↥tgt.algebra}
    {𝒜 : ZMod 2 → Submodule ℂ ↥tgt.algebra} {F : ℕ → Ideal ↥tgt.algebra}
    (hActual : IsActualConeBulkStructure tgt (chartAlgEquiv tgt) 𝒢 𝒜 F)
    {c : CIdx[↥QW, dseq]} {y : ↥tgt.algebra} {i : ℤ × ZMod 2}
    (hy : y ∈ 𝒢 i) (hne : chartIndexDegree degC c ≠ i) :
    chartCoeffHom tgt c y = 0 := by
  classical
  have hgrade : y ∈ 𝒜 i.2 := by
    have hiff := (isActualConeBulkStructure_iff tgt (chartAlgEquiv tgt) 𝒢 𝒜 F).mp hActual
    exact (hiff.2.1 i.2 y).mpr ((hiff.1 i.1 i.2 y).mp hy).2
  by_cases hsq : ∀ a, c.2.2 a ≤ 1
  · rw [chartCoeffHom_apply_of_le_one tgt c y hsq]
    let β : ↥QW := c.1.2
    let ν : BulkIdx[dseq] := (c.2.1, c.2.2.support)
    by_cases hpar : ((ν.2.card : ℕ) : ZMod 2) = i.2
    · have hdegree_eq : chartIndexDegree degC c =
          (2 * (c.1.1.1 : ℤ) - 2 * c.1.1.2 + degC β +
            (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1,
           ((ν.2.card : ℕ) : ZMod 2)) := rfl
      have hi1 : i.1 ≠ 2 * (c.1.1.1 : ℤ) - 2 * c.1.1.2 + degC β +
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1 := by
        intro h
        apply hne
        rw [hdegree_eq]
        exact Prod.ext h.symm hpar
      have hcomp : ∀ u : ℤ, u ≠ i.1 →
          degreewiseCompletionComponent tgt.quotData (chartAlgEquiv tgt y) u = 0 := by
        intro u hu
        have hiff := (isActualConeBulkStructure_iff tgt (chartAlgEquiv tgt) 𝒢 𝒜 F).mp hActual
        exact ((hiff.1 i.1 i.2 y).mp hy).1 u hu
      have hmem := coneBulkCoefficient_mem_of_degree tgt i.1 (chartAlgEquiv tgt y)
        hcomp β ν
      have hdeg : i.1 - degC β -
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1 ≠
          (c.1.1.1 : ℤ) * 2 + c.1.1.2 * (-2) := by
        intro heq
        apply hi1
        linarith
      have hzero : chartLaur.presentation.coefficient c.1.1.1 c.1.1.2
          (coneBulkCoefficient tgt β ν (chartAlgEquiv tgt y)) = 0 := by
        let d : ℤ := i.1 - degC β -
          (CountableSuperPolynomialAlgebra.monomialBidegree dseq ν).1
        let z : chartLaur.grading d :=
          ⟨coneBulkCoefficient tgt β ν (chartAlgEquiv tgt y), hmem⟩
        have hcz := chartLaur.presentation.coefficient_eq_zero c.1.1.1 c.1.1.2 d
          ((chartLaur.presentation.degreeEquiv d).symm z) hdeg
        simpa [z] using hcz
      rw [chartLaurCoeff_apply]
      exact hzero
    · have hzero : coneBulkCoefficient tgt β ν (chartAlgEquiv tgt y) = 0 :=
        coneBulkCoefficient_eq_zero_of_mem_parity tgt (chartAlgEquiv tgt) 𝒢 𝒜 F hActual
          hgrade β ν hpar
      rw [hzero]
      exact chartLaurCoeff_zero c.1.1.1 c.1.1.2
  · rw [chartCoeffHom_apply_of_not_le_one tgt c y hsq]

/-- The chart coefficient of an element equals the chart coefficient of its homogeneous component
of the same chart bidegree. -/
theorem chartCoeffHom_decompose_single
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    {𝒢 : ℤ × ZMod 2 → Submodule ℂ ↥tgt.algebra}
    {𝒜 : ZMod 2 → Submodule ℂ ↥tgt.algebra} {F : ℕ → Ideal ↥tgt.algebra}
    (hActual : IsActualConeBulkStructure tgt (chartAlgEquiv tgt) 𝒢 𝒜 F)
    [GradedRing 𝒢]
    (x : ↥tgt.algebra) (c : CIdx[↥QW, dseq]) :
    chartCoeffHom tgt c x =
      chartCoeffHom tgt c
        ((DirectSum.decompose 𝒢 x (chartIndexDegree degC c) :
          𝒢 (chartIndexDegree degC c)) : ↥tgt.algebra) := by
  classical
  let d := chartIndexDegree degC c
  have hxsum : x = ∑ j ∈ (DirectSum.decompose 𝒢 x).support,
      ((DirectSum.decompose 𝒢 x j : 𝒢 j) : ↥tgt.algebra) :=
    (DirectSum.sum_support_decompose 𝒢 x).symm
  conv_lhs => rw [hxsum]
  rw [map_sum]
  change (∑ j ∈ (DirectSum.decompose 𝒢 x).support,
      chartCoeffHom tgt c ((DirectSum.decompose 𝒢 x j : 𝒢 j) : ↥tgt.algebra)) =
    chartCoeffHom tgt c ((DirectSum.decompose 𝒢 x d : 𝒢 d) : ↥tgt.algebra)
  apply Finset.sum_eq_single d
  · intro j _ hjd
    exact chartCoeffHom_eq_zero_of_mem_grading_ne (tgt := tgt) (degC := degC)
      (𝒢 := 𝒢) (𝒜 := 𝒜) (F := F) (hActual := hActual)
      (c := c) (y := ((DirectSum.decompose 𝒢 x j : 𝒢 j) : ↥tgt.algebra))
      (SetLike.coe_mem _) (by simpa [d] using Ne.symm hjd)
  · intro hd
    have hzero : DirectSum.decompose 𝒢 x d = 0 := DFinsupp.notMem_support_iff.mp hd
    change chartCoeffHom tgt c ((DirectSum.decompose 𝒢 x d : 𝒢 d) : ↥tgt.algebra) = 0
    rw [hzero]
    simp

/-- The additive subalgebra of the cone-bulk completion of elements with allowed chart support. -/
noncomputable def chartSubalgebra
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')) :
    Subalgebra ℂ ↥tgt.algebra where
  carrier := {x | ∀ i, chartCoeffHom tgt i x ≠ 0 →
    i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup}
  zero_mem' := by
    intro i hi
    exact absurd (map_zero (chartCoeffHom tgt i)) hi
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add] at hi
    by_cases hxi : chartCoeffHom tgt i x = 0
    · have hyi : chartCoeffHom tgt i y ≠ 0 := by
        intro hy0
        apply hi
        rw [hxi, hy0, add_zero]
      exact hy i hyi
    · exact hx i hxi
  one_mem' := by
    intro i hi
    have h0 := chartCoeffHom_one_eq_zero tgt i hi
    rw [h0]
    exact (chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup).zero_mem
  mul_mem' := by
    intro x y hx hy i hi
    obtain ⟨a, b, hab, ha, hb⟩ := chartCoeffHom_mul_support tgt x y i hi
    rw [← hab]
    exact (chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup).add_mem
      (hx a ha) (hy b hb)
  algebraMap_mem' := by
    intro c i hi
    have hsmul : ∀ (a : ℂ) (x : ↥tgt.algebra),
        chartCoeffHom tgt i (a • x) = a • chartCoeffHom tgt i x := by
      intro a x
      by_cases hsq : ∀ p, i.2.2 p ≤ 1
      · rw [chartCoeffHom_apply_of_le_one tgt i (a • x) hsq,
            chartCoeffHom_apply_of_le_one tgt i x hsq]
        rw [chartLaurCoeff_apply, chartLaurCoeff_apply]
        rw [map_smul (chartAlgEquiv tgt), map_smul (coneBulkCoefficient tgt i.1.2 _),
          map_smul (chartLaur.presentation.coefficient i.1.1.1 i.1.1.2)]
      · rw [chartCoeffHom_apply_of_not_le_one tgt i (a • x) hsq,
            chartCoeffHom_apply_of_not_le_one tgt i x hsq, smul_zero]
    have h1 : chartCoeffHom tgt i (algebraMap ℂ ↥tgt.algebra c) =
        c • chartCoeffHom tgt i (1 : ↥tgt.algebra) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact hsmul c 1
    have hone : chartCoeffHom tgt i (1 : ↥tgt.algebra) ≠ 0 := by
      intro h0
      apply hi
      rw [h1, h0, smul_zero]
    have hzero := chartCoeffHom_one_eq_zero tgt i hone
    rw [hzero]
    exact (chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup).zero_mem

/-- The chosen actual cone-bulk grading package of the completion. -/
noncomputable def chartAmbientStructure
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq) :
    Σ (grading : ℤ × ZMod 2 → Submodule ℂ ↥tgt.algebra)
      (_ : GradedRing grading)
      (_ : @SupercommutativeAlgebra ℂ _ ↥tgt.algebra _ _ grading _)
      (𝒜 : ZMod 2 → Submodule ℂ ↥tgt.algebra)
      (_ : GradedAlgebra 𝒜),
      ℕ → Ideal ↥tgt.algebra :=
  Classical.choose (actualConeBulkSuperGrading_exists tgt (chartAlgEquiv tgt))

/-- The actual cone-bulk structure of the chosen ambient grading. -/
theorem chartAmbientStructure_actual
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq) :
    IsActualConeBulkStructure tgt (chartAlgEquiv tgt)
      (chartAmbientStructure tgt).1
      (chartAmbientStructure tgt).2.2.2.1
      (chartAmbientStructure tgt).2.2.2.2.2 := by
  unfold chartAmbientStructure
  exact (Classical.choose_spec
    (actualConeBulkSuperGrading_exists tgt (chartAlgEquiv tgt))).2.1

/-- The chart subalgebra is homogeneous for the chosen ambient cone-bulk grading. -/
theorem chartSubalgebra_homogeneous
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    [GradedRing (chartAmbientStructure tgt).1] :
    DirectSum.SetLike.IsHomogeneous (chartAmbientStructure tgt).1
      (chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup) := by
  classical
  intro i x hx c hc
  have hdeg : chartIndexDegree degC c = i := by
    by_contra hne
    exact hc (chartCoeffHom_eq_zero_of_mem_grading_ne (tgt := tgt) (degC := degC)
      (𝒢 := (chartAmbientStructure tgt).1)
      (𝒜 := (chartAmbientStructure tgt).2.2.2.1)
      (F := (chartAmbientStructure tgt).2.2.2.2.2)
      (hActual := chartAmbientStructure_actual tgt)
      (c := c)
      (y := ((DirectSum.decompose (chartAmbientStructure tgt).1 x i :
        (chartAmbientStructure tgt).1 i) : ↥tgt.algebra))
      (SetLike.coe_mem _) hne)
  have hc' : chartCoeffHom tgt c
      ((DirectSum.decompose (chartAmbientStructure tgt).1 x
        (chartIndexDegree degC c) :
        (chartAmbientStructure tgt).1 (chartIndexDegree degC c)) : ↥tgt.algebra) ≠ 0 := by
    rw [hdeg]
    exact hc
  have hxne : chartCoeffHom tgt c x ≠ 0 := by
    rw [chartCoeffHom_decompose_single (tgt := tgt) (degC := degC)
      (𝒢 := (chartAmbientStructure tgt).1)
      (𝒜 := (chartAmbientStructure tgt).2.2.2.1)
      (F := (chartAmbientStructure tgt).2.2.2.2.2)
      (hActual := chartAmbientStructure_actual tgt) x c]
    exact hc'
  exact hx c hxne

/-- The bidegree subgroup on the chart subalgebra obtained from the chosen ambient grading. -/
noncomputable abbrev chartSubalgebraGrading
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (i : ℤ × ZMod 2) : AddSubgroup ↥(chartSubalgebra (tgt := tgt) (degC := degC)
      e bound hb0 hsup) :=
  ((chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup).grading
    (chartAmbientStructure tgt).1 i).toAddSubgroup

/-- The chosen bidegrees make the chart subalgebra a graded ring. -/
noncomputable instance chartSubalgebraGradedRing
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')) :
    GradedRing (chartSubalgebraGrading (tgt := tgt) (degC := degC)
      e bound hb0 hsup) := by
  classical
  letI : GradedRing (chartAmbientStructure tgt).1 := (chartAmbientStructure tgt).2.1
  let R' := chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup
  have hHom : DirectSum.SetLike.IsHomogeneous (chartAmbientStructure tgt).1 R' :=
    chartSubalgebra_homogeneous (tgt := tgt) (degC := degC) e bound hb0 hsup
  let hGA : GradedAlgebra (R'.grading (chartAmbientStructure tgt).1) :=
    Subalgebra.gradedAlgebra hHom
  exact
    { decompose' := hGA.decompose'
      left_inv := hGA.left_inv
      right_inv := hGA.right_inv
      one_mem := hGA.one_mem
      mul_mem := fun {_ _} {_ _} ha hb => hGA.mul_mem ha hb }

/-- The chart subalgebra with its chosen bidegree grading is a supercommutative ring. -/
noncomputable instance chartSubalgebraSupercommutativeRing
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')) :
    HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.SupercommutativeRing
      ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup) := by
  classical
  letI : GradedRing (chartAmbientStructure tgt).1 := (chartAmbientStructure tgt).2.1
  let R' := chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup
  let hSCA : @SupercommutativeAlgebra ℂ _ ↥tgt.algebra _ _
      (chartAmbientStructure tgt).1 _ := (chartAmbientStructure tgt).2.2.1
  refine
    { grading := chartSubalgebraGrading (tgt := tgt) (degC := degC) e bound hb0 hsup
      graded := chartSubalgebraGradedRing (tgt := tgt) (degC := degC) e bound hb0 hsup
      supercomm := ?_ }
  intro i j a b ha hb
  apply Subtype.ext
  have haA : (a : ↥tgt.algebra) ∈ hSCA.toSupercommutativeRing.grading i := by
    have hmem : a ∈ (chartSubalgebra (tgt := tgt) (degC := degC)
        e bound hb0 hsup).grading (chartAmbientStructure tgt).1 i := ha
    have ha' : (a : ↥tgt.algebra) ∈ (chartAmbientStructure tgt).1 i :=
      (Subalgebra.mem_grading_iff _ _).mp hmem
    rw [← hSCA.grading_eq_ringGrading i]
    exact ha'
  have hbA : (b : ↥tgt.algebra) ∈ hSCA.toSupercommutativeRing.grading j := by
    have hmem : b ∈ (chartSubalgebra (tgt := tgt) (degC := degC)
        e bound hb0 hsup).grading (chartAmbientStructure tgt).1 j := hb
    have hb' : (b : ↥tgt.algebra) ∈ (chartAmbientStructure tgt).1 j :=
      (Subalgebra.mem_grading_iff _ _).mp hmem
    rw [← hSCA.grading_eq_ringGrading j]
    exact hb'
  have h := hSCA.toSupercommutativeRing.supercomm haA hbA
  by_cases hodd : i.2 = 1 ∧ j.2 = 1
  · have hh : (a : ↥tgt.algebra) * (b : ↥tgt.algebra) =
        -((b : ↥tgt.algebra) * (a : ↥tgt.algebra)) := by
      simpa [hodd] using h
    simpa [hodd, Subalgebra.coe_mul] using hh
  · have hh : (a : ↥tgt.algebra) * (b : ↥tgt.algebra) =
        (b : ↥tgt.algebra) * (a : ↥tgt.algebra) := by
      simpa [hodd] using h
    simpa [hodd, Subalgebra.coe_mul] using hh

/-- Membership in the chart subalgebra grading is membership of the underlying element in the
chosen ambient grading. -/
theorem mem_chartSubalgebraGrading_iff
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (x : ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup))
    (i : ℤ × ZMod 2) :
    x ∈ chartSubalgebraGrading (tgt := tgt) (degC := degC) e bound hb0 hsup i ↔
      (x : ↥tgt.algebra) ∈ (chartAmbientStructure tgt).1 i := by
  change x ∈ (chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup).grading
    (chartAmbientStructure tgt).1 i ↔ (x : ↥tgt.algebra) ∈ (chartAmbientStructure tgt).1 i
  exact Subalgebra.mem_grading_iff _ _

end HodgeAtoms
