module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_sum
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_word_series
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.words.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_stage_coordinate
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms.QRR

/-- Uniform coefficient extraction for a normalized word sum, with a
Novikov monomial and an inverse-lambda power. -/
theorem wordSum_stage_coordinate {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype J]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (L : ℕ) (d : Γ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      let π := Ideal.Quotient.mkₐ ℂ (filtration ω w pos n)
      ∀ (P : ZMod 2 → AddSubgroup (Stage ω w pos n)), IsSuperParity P →
      (∀ j, π (polyVar Γ w j) ∈ P (w j)) →
      ∀ (K : ℕ) (e : Γ) (k : ℕ) (C : List J → ℂ),
      (∀ (r : ℕ) (v : Fin r → J) (σ : Equiv.Perm (Fin r)),
        C (List.ofFn (v ∘ σ)) = (bulkKoszulSign (w ∘ v) σ : ℂ) * C (List.ofFn v)) →
      ∀ f : Poly Γ w, π f = π (polyMonomial Γ w K e) *
        ((k.factorial : ℂ)⁻¹ • wordSum w k
          (fun v => algebraMap ℂ _ (C (List.ofFn v))) (fun j => π (polyVar Γ w j))) →
      (polyBasis Γ w).repr f ((L,d),(a,s)) =
        if K = L ∧ e = d ∧ m.degree = k then
          descendantBulkCoefficient (fun j => decide (Odd (w j))) m C else 0 := by
  obtain ⟨N,hN⟩ := polyBasis_repr_eq_of_eventually_mk_eq ω w pos hω hω0 ((L,d),(a,s))
  refine ⟨N, ?_⟩
  intro n hn π P hP hvar K e k C hC f hf
  let T := (Finset.univ : Finset (Fin k → J)).image fun v => ∑ j, Finsupp.single (v j) 1
  let D := fun v => descendantBulkCoefficient (fun j => decide (Odd (w j))) v C
  have hmem : m ∈ T ↔ m.degree = k := by
    constructor
    · intro hm
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hm
      rw [← hv, map_sum]
      simp [Finsupp.degree_single]
    · intro hm
      have hk : m.toMultiset.toList.length = k := by
        rw [Multiset.length_toList, Finsupp.card_toMultiset, ← hm]
        rfl
      clear hm
      subst k
      refine Finset.mem_image.mpr ⟨m.toMultiset.toList.get, Finset.mem_univ _, ?_⟩
      have he : Finsupp.toMultiset (∑ j, Finsupp.single (m.toMultiset.toList.get j) 1) =
          m.toMultiset := by
        rw [map_sum]
        simp only [Finsupp.toMultiset_single, one_smul, ← bulkQDETRRCoeOfFnSingletonSum,
          List.ofFn_get, Multiset.coe_toList]
      ext j
      rw [← Finsupp.count_toMultiset, he, Finsupp.count_toMultiset]
  let g := fun v : J →₀ ℕ => D v • (polyMonomial Γ w K e *
    ((v.support.sort (· ≤ ·)).map fun j => polyVar Γ w j ^ v j).prod)
  have hg : π f = π (∑ v ∈ T, g v) := by
    rw [hf, wordSum_eq_sum_finsupp_descendantBulkCoefficient hP w _ hvar C hC k,
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [g, D]
    rw [map_smul, map_mul, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_pow]
    rw [← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]
  rw [hN n hn f _ hg, map_sum, Finsupp.finsetSum_apply]
  have hcoord (v : J →₀ ℕ) : (polyBasis Γ w).repr (g v) ((L,d),(a,s)) =
      if K = L ∧ e = d ∧ v = m then D v else 0 := by
    apply polyBasis_repr_sorted_monomial w L d m a s ha hs
    rintro ⟨j,hj,ho,hv⟩
    exact descendantBulkCoefficient_of_repeated _ v C ⟨j,hj,decide_eq_true ho,hv⟩
  by_cases hm : m ∈ T
  · rw [Finset.sum_eq_single_of_mem m hm, hcoord]
    · simp [hmem.mp hm, D]
    · intro v _ hv; rw [hcoord]; simp [hv]
  · rw [Finset.sum_eq_zero, ite_eq_right (fun h => hm (hmem.mpr h.2.2))]
    intro v hv
    have hne : v ≠ m := fun h => hm (h ▸ hv)
    rw [hcoord]; simp [hne]

end HodgeAtoms.QRR
