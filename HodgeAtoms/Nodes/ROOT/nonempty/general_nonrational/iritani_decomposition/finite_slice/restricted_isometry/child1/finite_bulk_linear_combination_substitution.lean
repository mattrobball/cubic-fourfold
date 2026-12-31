module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.homogeneous_finite_rows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_homogeneous_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_substitution_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

attribute [local irreducible] degreewiseBulkCoordinateCompletion coneBulkCoefficient

/-- Finite rows of the chosen columns preserve any common linear constraint
in addition to the prescribed bidegree. -/
private theorem finiteBulkRowConditions
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {dτ : Pos → ℕ}
    (dataτ : ConeBulkCompletionData ℂ S GS M degM wt dτ)
    (G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (U : Finset Pos) {K J : Type} [Fintype K] (enum : Pos ≃ J) (coords : K → J →₀ ℂ)
    (δ : K → ℕ) (d : Pos → ℕ) (hc : ∀ i a, coords i (enum a) ≠ 0 → d a = δ i)
    (v : K → {x : coneBulkCompletedAlgebra dataτ // x ∈ finiteConeBulkCompletion dataτ U})
    (hv : ∀ i, (v i).val ∈ G (2 - (δ i : ℤ), (δ i : ZMod 2)))
    (V : Submodule ℂ (coneBulkCompletedAlgebra dataτ)) (hV : ∀ i, (v i).val ∈ V) :
    let y (a : Pos) := ∑ i : K, coords i (enum a) • (v i).val
    (Function.support y).Finite ∧ (∀ a, y a ∈ G (2 - (d a : ℤ), (d a : ZMod 2))) ∧
    ∀ a, y a ∈ V := by
  intro y
  have hr := homogeneousFiniteRows (E := coneBulkCompletedAlgebra dataτ) enum coords δ d hc
    (fun n => G (2 - (n : ℤ), (n : ZMod 2))) (fun i => (v i).val) hv
  refine ⟨hr.1, hr.2.1, ?_⟩
  intro a
  exact Submodule.sum_mem V fun i _ => V.smul_mem _ (hV i)

/-- Rescaling the Laurent index by a fixed stride preserves the zero array. -/
private theorem strideArray_zero
    {M K : Type} [AddCommMonoid M] (stride : ℤ) (f : M → (K →₀ ℕ) → ℤ → ℂ)
    (hzero : ∀ k, f 0 0 k = 0) (k : ℤ) :
    (if stride ∣ k then f 0 0 (k / stride) else 0) = 0 := by
  by_cases hd : stride ∣ k
  · rw [if_pos hd]
    exact hzero (k / stride)
  · rw [if_neg hd]

/-- The degree and parity constraints pass to the stride-rescaled array. -/
private theorem strideArray_deg
    {M K : Type} [AddCommMonoid M] (degM : M →+ ℤ) (du stride : ℤ)
    (δ : K → ℕ) (i : K) (f : M → (K →₀ ℕ) → ℤ → ℂ)
    (hdeg : ∀ β (n : K →₀ ℕ) k, (∀ j, Odd (δ j) → n j ≤ 1) → f β n k ≠ 0 →
      degM β + du * (stride * k) + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) =
        2 - (δ i : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (δ i : ZMod 2))
    (β : M) (n : K →₀ ℕ) (k : ℤ)
    (hn : ∀ j, Odd (δ j) → n j ≤ 1)
    (hk : (if stride ∣ k then f β n (k / stride) else 0) ≠ 0) :
    degM β + du * k + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) =
      2 - (δ i : ℤ) ∧
    n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (δ i : ZMod 2) := by
  by_cases hd : stride ∣ k
  · rw [if_pos hd] at hk
    have he := hdeg β n (k / stride) hn hk
    rw [Int.mul_ediv_cancel' hd] at he
    exact he
  · rw [if_neg hd] at hk
    exact absurd rfl hk

/-- Nested zero tests for the z-exponent and the stride agree with one conjunction. -/
private theorem strideCoeff_eq (stride : ℤ) (z : ℕ) (k : ℤ) (a : ℂ) :
    (if z = 0 then if stride ∣ k then a else 0 else 0) =
      if z = 0 ∧ stride ∣ k then a else 0 := by
  by_cases hz : z = 0
  · by_cases hd : stride ∣ k
    · rw [if_pos hz, if_pos hd, if_pos (And.intro hz hd)]
    · rw [if_pos hz, if_neg hd, if_neg (fun h => hd h.2)]
  · rw [if_neg hz, if_neg (fun h => hz h.1)]

/-- A cone-bulk coefficient vanishing on each vector vanishes on every complex
linear combination of them. -/
private theorem coneBulkCoefficient_sum_smul_eq_zero
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {dτ : Pos → ℕ}
    (dataτ : ConeBulkCompletionData ℂ S GS M degM wt dτ) {K : Type} [Fintype K]
    (β : M) (ν : ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)})
    (c : K → ℂ) (v : K → coneBulkCompletedAlgebra dataτ)
    (hv : ∀ i, coneBulkCoefficient dataτ β ν (v i) = 0) :
    coneBulkCoefficient dataτ β ν (∑ i : K, c i • v i : coneBulkCompletedAlgebra dataτ) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hv i, smul_zero]

/-- A complex linear combination of elements of the finite-coordinate part
stays in it. -/
private theorem finiteBulkSmulSum_mem
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {dτ : Pos → ℕ}
    (dataτ : ConeBulkCompletionData ℂ S GS M degM wt dτ) {K : Type} [Fintype K]
    (U : Finset Pos) (c : K → ℂ) (v : K → coneBulkCompletedAlgebra dataτ)
    (hv : ∀ i, v i ∈ finiteConeBulkCompletion dataτ U) :
    (∑ i : K, c i • v i : coneBulkCompletedAlgebra dataτ) ∈ finiteConeBulkCompletion dataτ U := by
  rw [mem_finiteConeBulkCompletion dataτ U]
  intro β ν hν
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul, (mem_finiteConeBulkCompletion dataτ U (v i)).mp (hv i) β ν hν, smul_zero]

attribute [local instance] LaurentGradedCompletionData.commRing
  LaurentGradedCompletionData.algebra

/-- Realize a family of homogeneous Laurent arrays once and use the same
elements in all rows of a degree-preserving substitution matrix. -/
@[blueprint "finite_bulk_linear_combination_substitution"]
theorem finiteBulkLinearCombinationSubstitution
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (hpos : ∀ β, β ≠ 0 → 0 < wt β)
    (hfinite : ∀ B : ℝ, {β | wt β < B}.Finite)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ)
    (K : Type) [Fintype K] (δ : K → ℕ)
    (τIndex : K ↪ Pos) (hτ : ∀ i, dτ (τIndex i) = δ i)
    (J : Type) (enum : Pos ≃ J) (coords : K → J →₀ ℂ)
    (hc : ∀ i a, coords i (enum a) ≠ 0 → d a = δ i)
    (hdu : du ≠ 0) (stride : ℤ)
    (f : K → M → (K →₀ ℕ) → ℤ → ℂ)
    (hzero : ∀ i k, f i 0 0 k = 0)
    (hdeg : ∀ i β (n : K →₀ ℕ) k, (∀ j, Odd (δ j) → n j ≤ 1) → f i β n k ≠ 0 →
      degM β + du * (stride * k) + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (δ i : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (δ i : ZMod 2)) :
    letI := laur.commRing
    letI := laur.algebra
    let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
    let sourceGenerators := laurentConeBulkGenerators du laur M degM wt d data
    let targetGenerators := laurentConeBulkGenerators du laur M degM wt dτ dataτ
    ∃ (v : K → {x : coneBulkCompletedAlgebra dataτ // x ∈ Aτ})
      (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
      (∀ i β (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ j, Odd (δ j) → n j ≤ 1) →
        let n' := Finsupp.mapDomain τIndex n
        laur.presentation.coefficient z k
          (coneBulkCoefficient dataτ β
            (n'.subtypeDomain (fun j => Even (dτ j)),
              n'.support.subtype (fun j => Odd (dτ j))) (v i).val) =
            if z = 0 ∧ stride ∣ k then f i β n (k / stride) else 0) ∧
      (∀ x, σ (laurentConeBulkScalar du laur M degM wt d data x) =
        laurentConeBulkScalar du laur M degM wt dτ dataτ x) ∧
      (∀ β : M, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) ∧
      (∀ a, σ (sourceGenerators.2.2.2 a) = ∑ i : K, coords i (enum a) • (v i).val) ∧
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x →
        ConeBulkTruncationZero dataτ n (σ x)) ∧
      ∀ x, σ x ∈ Aτ := by
  obtain ⟨st, -, hG, -⟩ := actualConeBulkSuperGrading_exists dataτ AlgEquiv.refl
  let G0 : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ) := st.1
  let P0 : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ) := st.2.2.2.1
  let F0 : ℕ → Ideal (coneBulkCompletedAlgebra dataτ) := st.2.2.2.2.2
  have hG0 : IsActualConeBulkStructure dataτ AlgEquiv.refl G0 P0 F0 := hG
  have hg (i : K) := finiteBulkHomogeneousRealization du laur M degM wt hfinite hdu dτ
    dataτ G0 P0 F0 hG0 K δ τIndex hτ (δ i)
    (fun β n k => if stride ∣ k then f i β n (k / stride) else 0)
    (fun k => strideArray_zero stride (f i) (hzero i) k)
    (fun β n k hn hk =>
      strideArray_deg degM du stride δ i (f i) (hdeg i) β n k hn hk)
  choose v hv using hg
  have hvG : ∀ i, (v i).val ∈ G0 (2 - (δ i : ℤ), (δ i : ZMod 2)) :=
    fun i => (hv i).1
  have hv0 : ∀ i, coneBulkCoefficient dataτ 0 (0, ∅) (v i).val = 0 :=
    fun i => (hv i).2.1
  have hrows := homogeneousFiniteRows (E := coneBulkCompletedAlgebra dataτ) enum coords δ d hc
    (fun n => G0 (2 - (n : ℤ), (n : ZMod 2))) (fun i => (v i).val) hvG
  have hsupp : (Function.support
      (fun a => ∑ i : K, coords i (enum a) • (v i).val)).Finite := hrows.1
  have hy_deg : ∀ a, (∑ i : K, coords i (enum a) • (v i).val) ∈
      G0 (2 - (d a : ℤ), (d a : ZMod 2)) := hrows.2.1
  have hy_zero : ∀ a, coneBulkCoefficient dataτ 0 (0, ∅)
      (∑ i : K, coords i (enum a) • (v i).val : coneBulkCompletedAlgebra dataτ) = 0 := fun a =>
    coneBulkCoefficient_sum_smul_eq_zero dataτ 0 (0, ∅) (fun i => coords i (enum a))
      (fun i => (v i).val) hv0
  have hy_mem := fun a => finiteBulkSmulSum_mem dataτ (Finset.univ.map τIndex)
    (fun i => coords i (enum a)) (fun i => (v i).val) (fun i => (v i).property)
  have hex0 := finiteBulkSubstitutionExtension du laur M degM wt hpos hfinite d dτ data dataτ
  have hex1 := hex0 G0 P0 F0 hG0 (Finset.univ.map τIndex)
    (fun a => ∑ i : K, coords i (enum a) • (v i).val)
  have hex2 := hex1 hsupp
  have hex3 := hex2 hy_deg
  have hex4 := hex3 hy_zero
  have hex := hex4 hy_mem
  refine hex.elim fun σ hσ => ?_
  refine ⟨v, σ, ?_, hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2⟩
  intro i β n z k hn
  exact ((hv i).2.2 β n z k hn).trans (strideCoeff_eq stride z k (f i β n (k / stride)))

end HodgeAtoms
