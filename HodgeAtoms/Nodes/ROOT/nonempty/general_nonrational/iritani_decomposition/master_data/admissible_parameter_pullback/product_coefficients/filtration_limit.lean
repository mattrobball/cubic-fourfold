module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.cone_bulk_zero_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom

public section

open scoped TensorProduct DirectSum Classical BigOperators

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- In an actual cone-bulk structure, an element lying in the filtration ideal at the coefficient
level of `(c, mb)` has zero cone-bulk coefficient at `(c, mb)`. -/
theorem coneBulkCoefficient_eq_zero_of_mem_filtration
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A) (F : ℕ → Ideal A)
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (c : M) (mb : BulkIndex[d]) (x : A)
    (hx : x ∈ F (coneBulkCoefficientLevel wt c mb)) :
    coneBulkCoefficient data c mb (e x) = 0 := by
  have hlim : ∀ w : ℤ,
      (data.quotData.quotientTower w).limπ (coneBulkCoefficientLevel wt c mb)
        (degreewiseCompletionComponent data.quotData (e x) w) = 0 :=
    (isActualConeBulkStructure_filtration_iff data e grading 𝒜 F hstruct
      (coneBulkCoefficientLevel wt c mb) x).mp hx
  rw [coneBulkCoefficient_eq_levelLift data c mb (e x)]
  exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ data.quotData
    (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
    (coneTensorCoefficient_eq_zero_of_mem data c mb) (e x) hlim

/-- In an actual cone-bulk structure, if `x` agrees with a finite sum `∑ i ∈ s, f i` modulo the
filtration ideal at the coefficient level of `(c, mb)`, then its cone-bulk coefficient at `(c, mb)`
is the finite sum of the cone-bulk coefficients of `f i`. -/
theorem coneBulkCoefficient_eq_sum_of_sub_mem_filtration
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A) (F : ℕ → Ideal A)
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (c : M) (mb : BulkIndex[d]) {ι : Type*} (s : Finset ι) (f : ι → A) (x : A)
    (hx : x - ∑ i ∈ s, f i ∈ F (coneBulkCoefficientLevel wt c mb)) :
    coneBulkCoefficient data c mb (e x) =
      ∑ i ∈ s, coneBulkCoefficient data c mb (e (f i)) := by
  have h0 := coneBulkCoefficient_eq_zero_of_mem_filtration data e grading 𝒜 F hstruct c mb
    (x - ∑ i ∈ s, f i) hx
  rw [map_sub, map_sub, map_sum, map_sum] at h0
  exact sub_eq_zero.mp h0

/-- The cone-bulk coefficient of `1` at `(c, mb)` is `1` when `c = 0` and `mb = (0, ∅)`, and `0`
otherwise. -/
theorem coneBulkCoefficient_one_eq_ite
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M) (mb : BulkIndex[d]) :
    coneBulkCoefficient data c mb (1 : degreewiseBulkCoordinateCompletion data.quotData) =
      if c = 0 ∧ mb = (0, ∅) then 1 else 0 := by
  by_cases h : c = 0 ∧ mb = (0, ∅)
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact coneBulkCoefficient_one data
  · rw [ite_eq_right h]
    have hB : ((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
          (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra) (0, ∅) = 1 := by
      rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
      have hfun : (fun s : EvenIdx[d] →₀ ℕ => MvPolynomial.monomial s (1 : R)) 0 =
          MvPolynomial.monomial (0 : EvenIdx[d] →₀ ℕ) (1 : R) := rfl
      rw [hfun, MvPolynomial.monomial_zero', MvPolynomial.C_1]
      have hext : (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra ∅ = 1 := by
        rw [ExteriorAlgebra.basis_apply]
        exact ExteriorAlgebra.ιMulti_zero_apply _
      rw [hext]
      exact (Algebra.TensorProduct.one_def (R := R) (A := MvPolynomial EvenIdx[d] R)
        (B := ExteriorAlgebra R (OddIdx[d] →₀ R))).symm
    let q := data.quotData
    let n := coneBulkCoefficientLevel wt c mb
    have hg := (QuotientComponentProductData.scalarSequence_apply q 1 n).trans (q.scalar_mk n 1)
    have happ := degreewiseCompletionLevelLift_of q n
      (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
      (coneTensorCoefficient_eq_zero_of_mem data c mb)
      0 (q.scalarSequence 1) _ hg
    have h1 : (1 : degreewiseBulkCoordinateCompletion q) =
        degreewiseCompletionOf q 0 (q.scalarSequence 1) := rfl
    rw [coneBulkCoefficient_eq_levelLift data c mb 1]
    change degreewiseCompletionLevelLift q n
      (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
      (coneTensorCoefficient_eq_zero_of_mem data c mb)
      (1 : degreewiseBulkCoordinateCompletion q) = 0
    rw [h1, happ]
    change coneTensorCoefficient (R := R) (S := S) (M := M) d c mb (algebraMap R _ 1) = 0
    rw [map_one]
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
      coneTensorCoefficient_tmul, ← hB, Module.Basis.repr_self, Finsupp.single_apply,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hc : c = 0
    · subst hc
      have hmb : (0, ∅) ≠ mb := fun heq => h ⟨rfl, heq.symm⟩
      rw [ite_eq_right hmb, zero_smul]
    · have hc' : (0 : M) ≠ c := fun heq => hc heq.symm
      rw [ite_eq_right hc', zero_smul, smul_zero]

/-- In an actual cone-bulk structure over a graded Laurent completion with nonzero `a`-degree and
positive curve weights, if `u = h + v` with `v` of bidegree `(0, 0)` and topologically nilpotent
and `u` is `z`-free at the constant index `(0, (0, ∅))`, then `v` has vanishing constant cone-bulk
coefficient, `h` is the `(0, 0)` Laurent coefficient of `u` at `(0, (0, ∅))`, and every coefficient
of `v` equals that of `u` minus `h` at the constant index. -/
theorem divisorSplit_const_eq_coeff
    {du : ℤ} (hdu : du ≠ 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) →
      ∀ (u v : A) (h : ℂ),
        u = algebraMap ℂ A h + v →
        v ∈ grading (0, 0) →
        (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, v ^ n ∈ F m) →
        (∀ (m : ℕ), 0 < m → ∀ k : ℤ,
          laur.presentation.coefficient m k (coneBulkCoefficient data 0 (0, ∅) (e u)) = 0) →
        coneBulkCoefficient data 0 (0, ∅) (e v) = 0 ∧
        h = laur.presentation.coefficient 0 0 (coneBulkCoefficient data 0 (0, ∅) (e u)) ∧
        ∀ (n : ℕ) (k : ℤ) (c : M) (mb : BulkIndex[d]),
          laur.presentation.coefficient n k (coneBulkCoefficient data c mb (e v)) =
            laur.presentation.coefficient n k (coneBulkCoefficient data c mb (e u)) -
              if n = 0 ∧ k = 0 ∧ c = 0 ∧ mb = (0, ∅) then h else 0 := by
  let := laur.commRing
  let := laur.algebra
  intro e grading 𝒜 F hstruct hwt u v h huv hv_gr hv_nil hu_zfree
  have hv_eq : v = u - algebraMap ℂ A h := eq_sub_of_add_eq' huv.symm
  have hev : e v = e u - h • (1 : coneBulkCompletedAlgebra data) := by
    rw [hv_eq, map_sub, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  let s : laur.carrier := coneBulkCoefficient data 0 (0, ∅) (e v)
  have hs_rel : s = coneBulkCoefficient data 0 (0, ∅) (e u) - h • (1 : laur.carrier) := by
    dsimp only [s]
    rw [hev, map_sub, map_smul, coneBulkCoefficient_one data]
  have hs_zfree : ∀ (m : ℕ), 0 < m → ∀ k : ℤ, laur.presentation.coefficient m k s = 0 := by
    intro m hm k
    rw [hs_rel, map_sub, map_smul, hu_zfree m hm k, laurentCoefficient_one,
      ite_eq_right (fun h0 => Nat.ne_of_gt hm h0.1), smul_zero, sub_zero]
  have hv_comp : ∀ w : ℤ, w ≠ 0 → degreewiseCompletionComponent data.quotData (e v) w = 0 :=
    ((((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hstruct).1 0 0 v).mp hv_gr).1
  have hs0 : s ∈ laur.grading 0 := by
    have hdeg := coneBulkCoefficient_mem_of_degree data 0 (e v) hv_comp 0 (0, ∅)
    have h0 : (0 : ℤ) - degM 0 -
        (CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅)).1 = 0 := by
      simp [CountableSuperPolynomialAlgebra.monomialBidegree]
    rwa [h0] at hdeg
  let c₀ : ℂ := laur.presentation.coefficient 0 0 s
  have hs_eq : s = algebraMap ℂ laur.carrier c₀ := by
    apply sub_eq_zero.mp
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, laurentCoefficient_one, smul_eq_mul]
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      simp [c₀]
    · rw [ite_eq_right hjk, mul_zero, sub_zero]
      by_cases hj : j = 0
      · subst hj
        have hk : k ≠ 0 := fun hk0 => hjk ⟨rfl, hk0⟩
        have hne : (0 : ℤ) ≠ (0 : ℕ) * 2 + k * du := by
          simp only [Nat.cast_zero, zero_mul, zero_add]
          exact (mul_ne_zero hk hdu).symm
        have h0 := laur.presentation.coefficient_eq_zero 0 k 0
          ((laur.presentation.degreeEquiv 0).symm ⟨s, hs0⟩) hne
        rwa [LinearEquiv.apply_symm_apply] at h0
      · exact hs_zfree j (Nat.pos_of_ne_zero hj) k
  obtain ⟨N, hN⟩ := hv_nil (coneBulkCoefficientLevel wt 0 (0, ∅))
  have hvN_zero : coneBulkCoefficient data 0 (0, ∅) (e (v ^ N)) = 0 :=
    coneBulkCoefficient_eq_zero_of_mem_filtration data e grading 𝒜 F hstruct 0 (0, ∅)
      (v ^ N) (hN N le_rfl)
  obtain ⟨E, -, hE, -⟩ := coneBulkZeroRestriction_exists_continuousAlgHom data hwt
  have hpow_zero : s ^ N = 0 := by
    have h1 : E (e v) = s := by
      dsimp only [s]
      rw [← hE (e v), ← coneBulkCoefficient_zero_eq_zeroRestriction data]
    have h2 : E (e (v ^ N)) = 0 := by
      rw [← hE (e (v ^ N)), ← coneBulkCoefficient_zero_eq_zeroRestriction data]
      exact hvN_zero
    rw [← h1, ← map_pow, ← map_pow]
    exact h2
  have hc0_zero : c₀ = 0 := by
    have h3 : (algebraMap ℂ laur.carrier c₀) ^ N = 0 := by rwa [← hs_eq]
    rw [← map_pow, Algebra.algebraMap_eq_smul_one] at h3
    have h4 := congrArg (laur.presentation.coefficient 0 0) h3
    rw [map_smul, laurentCoefficient_one, ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, mul_one,
      map_zero] at h4
    by_contra hne
    exact pow_ne_zero N hne h4
  have hs_zero : s = 0 := by
    rw [hs_eq, hc0_zero, map_zero]
  have hh_eq : h = laur.presentation.coefficient 0 0 (coneBulkCoefficient data 0 (0, ∅) (e u)) := by
    have h0 := congrArg (laur.presentation.coefficient 0 0) hs_rel
    rw [hs_zero, map_zero, map_sub, map_smul, laurentCoefficient_one, ite_eq_left ⟨rfl, rfl⟩,
      smul_eq_mul, mul_one] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  refine ⟨hs_zero, hh_eq, fun n k c mb => ?_⟩
  have hcm : coneBulkCoefficient data c mb (e v) =
      coneBulkCoefficient data c mb (e u) -
        h • (if c = 0 ∧ mb = (0, ∅) then (1 : laur.carrier) else 0) := by
    rw [hev, map_sub, map_smul, coneBulkCoefficient_one_eq_ite data c mb]
  rw [hcm, map_sub, map_smul]
  by_cases h1 : c = 0 ∧ mb = (0, ∅)
  · rw [ite_eq_left h1, laurentCoefficient_one, smul_eq_mul]
    by_cases h2 : n = 0 ∧ k = 0
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h2.2, h1.1, h1.2⟩, mul_one]
    · rw [ite_eq_right h2, ite_eq_right (fun h' => h2 ⟨h'.1, h'.2.1⟩), mul_zero]
  · rw [ite_eq_right h1, map_zero, smul_zero, ite_eq_right (fun h' => h1 ⟨h'.2.2.1, h'.2.2.2⟩)]

end HodgeAtoms.BlowupCoefficientRings
