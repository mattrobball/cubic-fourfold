module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.completion_discard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding.api
public noncomputable section
open scoped TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]
local notation "gen[" d "," e "," j "]" =>
  (if h : Even (d (e j)) then
    (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d]))
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])))

/-- Reading off the exponent of a single generator recovers its ordered index. -/
theorem chart_bulk_generator_index {N : ℕ} (d : Pos → ℕ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (j : Lex (Fin N × ℕ)) (b : CBulk[d]) (hs : ∀ i, b.2 i ≤ 1)
    (hb : gen[d,e,j] = (b.1, b.2.support)) :
    chartBulkToM e b = Finsupp.single j 1 := by
  classical
  have he := congrArg Prod.fst hb.symm
  have ho := congrArg Prod.snd hb.symm
  ext l
  rw [chartBulkToM_apply, Finsupp.single_apply]
  by_cases hj : Even (d (e j))
  · rw [dif_pos hj] at he ho
    have he' : b.1 = Finsupp.single ⟨e j, hj⟩ 1 := he
    have ho' : b.2 = 0 := Finsupp.support_eq_empty.mp ho
    by_cases hl : Even (d (e l))
    · rw [chartBulkExponent_apply_of_even _ hl, he', Finsupp.single_apply]
      simp only [Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq]
    · have hn : j ≠ l := fun h => hl (h ▸ hj)
      rw [chartBulkExponent_apply_of_not_even _ hl, ho', Finsupp.zero_apply, if_neg hn]
  · rw [dif_neg hj] at he ho
    have he' : b.1 = 0 := he
    have ho' : b.2.support = {⟨e j, Nat.not_even_iff_odd.mp hj⟩} := ho
    by_cases hl : Even (d (e l))
    · have hn : j ≠ l := fun h => hj (h.symm ▸ hl)
      rw [chartBulkExponent_apply_of_even _ hl, he', Finsupp.zero_apply, if_neg hn]
    · rw [chartBulkExponent_apply_of_not_even _ hl, ← chartBulkIndicator_of_le_one b.2 hs,
        chartBulkIndicator_apply, ho']
      simp only [Finset.mem_singleton, Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq, eq_comm]

variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ}
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
local notation "raw[" k "," q "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ]
    (1 : NatBulkSuperPolynomialAlgebra ℂ d))
local notation "mono[" k "," q "]" =>
  ((chartAlgEquiv tgt).symm (degreewiseCompletionCanonicalMap tgt.quotData raw[k,q]))

variable [Finset.HasAntidiagonal ↥QW] {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
local notation "J" => Lex (Fin N × ℕ)
local notation "B" => NatBulkSuperPolynomialAlgebra ℂ d
local notation "emb[" x "]" =>
  ((chartAlgEquiv tgt).symm (degreewiseCompletionCanonicalMap tgt.quotData
    ((1 : TensorProduct ℂ chartLaur.1 (AddMonoidAlgebra ℂ ↥QW)) ⊗ₜ[ℂ] x)))

/-- Ordered bulk products have the prescribed exponent whenever their coefficient is nonzero.
The argument uses multiplicative support, so it also covers products killed by odd squares. -/
theorem chart_sorted_bulk_support (k : ℤ) (q : ↥QW) (m : J →₀ ℕ) :
    let ξ : J → B := fun j => BBase[d] gen[d,e,j]
    let bulk := ((m.support.sort (· ≤ ·)).map fun j => ξ j ^ (m j)).prod
    ∀ i : CIdx[↥QW,d], chartCoeffHom tgt i ((chartAlgEquiv tgt).symm
      (degreewiseCompletionCanonicalMap tgt.quotData
        ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] bulk))) ≠ 0 →
      i.1 = ((0, k), q) ∧ chartBulkToM e i.2 = m := by
  classical
  intro ξ bulk
  let P (x : B) (a : J →₀ ℕ) := ∀ i : CIdx[↥QW,d], chartCoeffHom tgt i emb[x] ≠ 0 →
    i.1 = 0 ∧ chartBulkToM e i.2 = a
  have h1 : P 1 0 := by
    intro i hi
    have hunit : emb[(1 : B)] = 1 := by
      rw [← Algebra.TensorProduct.one_def]
      exact (congrArg (chartAlgEquiv tgt).symm
        (RingHom.map_one (degreewiseCompletionCanonicalMap tgt.quotData).toRingHom)).trans
        (RingHom.map_one (chartAlgEquiv tgt).symm.toAlgHom.toRingHom)
    rw [hunit] at hi
    rw [chartCoeffHom_one_eq_zero tgt i hi]
    exact ⟨rfl, chartBulkToM_zero e⟩
  have hm (x y : B) (a b : J →₀ ℕ) (hx : P x a) (hy : P y b) : P (x*y) (a+b) := by
    intro i hi
    have he : emb[x * y] = emb[x] * emb[y] := by
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [he] at hi
    obtain ⟨u, v, rfl, hu, hv⟩ := chartCoeffHom_mul_support tgt _ _ _ hi
    change u.1 + v.1 = 0 ∧ chartBulkToM e (u.2 + v.2) = _
    rw [(hx u hu).1, (hy v hv).1, zero_add, chartBulkToM_add, (hx u hu).2, (hy v hv).2]
    exact ⟨rfl, rfl⟩
  have hgen (j : J) : P (ξ j) (Finsupp.single j 1) := by
    rintro ⟨⟨⟨n, l⟩, β⟩, a, o⟩ hi
    by_cases hs : ∀ i, o i ≤ 1
    · rw [chartCoeffHom_apply_of_le_one tgt _ _ hs, AlgEquiv.apply_symm_apply,
        coneBulkCoefficient_eq_levelLift, degreewiseCompletionLevelLift_canonicalMap,
        Algebra.TensorProduct.one_def, AddMonoidAlgebra.one_def] at hi
      unfold ξ at hi
      rw [coneTensorCoefficient_basis] at hi
      by_cases h : gen[d,e,j] = (a, o.support) ∧ (0 : ↥QW) = β
      · rw [ite_eq_left h, chartLaurCoeff_one] at hi
        have hn : n = 0 ∧ l = 0 := by
          by_contra hh
          rw [ite_eq_right hh] at hi
          exact hi rfl
        exact ⟨Prod.ext (Prod.ext hn.1 hn.2) h.2.symm,
          chart_bulk_generator_index d e j (a, o) hs h.1⟩
      · rw [ite_eq_right h, chartLaurCoeff_zero] at hi
        exact (hi rfl).elim
    · exact (hi (chartCoeffHom_apply_of_not_le_one tgt _ _ hs)).elim
  have hp (j : J) (n : ℕ) : P (ξ j ^ n) (Finsupp.single j n) := by
    induction n with
    | zero => rw [pow_zero, Finsupp.single_zero]; exact h1
    | succ n ih =>
      rw [pow_succ, Finsupp.single_add]
      exact hm _ _ _ _ ih (hgen j)
  have hl (s : List J) : P ((s.map fun j => ξ j ^ m j).prod)
      ((s.map fun j => Finsupp.single j (m j)).sum) := by
    induction s with
    | nil => exact h1
    | cons j s ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
      exact hm _ _ _ _ (hp j _) ih
  have hbulk : P bulk m := by
    have h := hl (m.support.sort (· ≤ ·))
    rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset] at h
    have hsum : (∑ j ∈ m.support, Finsupp.single j (m j)) = m := Finsupp.sum_single m
    rw [hsum] at h
    exact h
  intro i hi
  have he : mono[k,q] * emb[bulk] = (chartAlgEquiv tgt).symm
      (degreewiseCompletionCanonicalMap tgt.quotData
        ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] bulk)) := by
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [← he] at hi
  obtain ⟨u, v, rfl, hu, hv⟩ := chartCoeffHom_mul_support tgt _ _ _ hi
  change u.1 + v.1 = _ ∧ chartBulkToM e (u.2 + v.2) = _
  rw [(hbulk v hv).1, add_zero, chartBulkToM_add, (hbulk v hv).2,
    chart_curve_monomial_support tgt k q u hu]
  exact ⟨rfl, by rw [show ((((0 : ℕ), k), q), (0 : CBulk[d])).2 = 0 from rfl,
    chartBulkToM_zero, zero_add]⟩

end HodgeAtoms
