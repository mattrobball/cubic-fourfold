module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.words.stage
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_stage_coordinate
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms.QRR

/-- Coefficient extraction from the full truncated word series. The threshold
depends only on the coordinate, not on the cutoffs or the evaluations. -/
theorem wordSeries_stage_coordinate {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype J]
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
      ∀ (T : Finset (ℕ × Γ)) (B : ℕ) (C : ℕ × Γ → List J → ℂ),
      (L,d) ∈ T → m.degree ≤ B →
      (∀ z ∈ T, ∀ (r : ℕ) (v : Fin r → J) (σ : Equiv.Perm (Fin r)),
        C z (List.ofFn (v ∘ σ)) = (bulkKoszulSign (w ∘ v) σ : ℂ) * C z (List.ofFn v)) →
      ∀ f : Poly Γ w, π f = wordSeries w B
        (fun _ v => ∑ z ∈ T, π (polyMonomial Γ w z.1 z.2) *
          algebraMap ℂ (Stage ω w pos n) (C z (List.ofFn v))) (fun j => π (polyVar Γ w j)) →
      (polyBasis Γ w).repr f ((L,d),(a,s)) =
        descendantBulkCoefficient (fun j => decide (Odd (w j))) m (C (L,d)) := by
  obtain ⟨N,hN⟩ := wordSum_stage_coordinate ω w pos hω hω0 L d m a s ha hs
  obtain ⟨M,hM⟩ := polyBasis_repr_eq_of_eventually_mk_eq ω w pos hω hω0 ((L,d),(a,s))
  refine ⟨max N M, ?_⟩
  intro n hn π P hP hvar T B C hT hB hC f hf
  let t := fun j => π (polyVar Γ w j)
  let q := fun z : ℕ × Γ => π (polyMonomial Γ w z.1 z.2)
  let E := fun (k : ℕ) (z : ℕ × Γ) =>
    q z * ((k.factorial : ℂ)⁻¹ • wordSum w k
      (fun v => algebraMap ℂ (Stage ω w pos n) (C z (List.ofFn v))) t)
  have comm (z : ℕ × Γ) (x : Stage ω w pos n) : x * q z = q z * x := by
    obtain ⟨y, hy⟩ : ∃ y, π y = x := Ideal.Quotient.mk_surjective x
    rw [← hy]
    dsimp only [q]
    rw [← map_mul, ← map_mul, polyMonomial_comm]
  have expand : π f = ∑ k ∈ Finset.range (B+1), ∑ z ∈ T, E k z := by
    rw [hf, wordSeries_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordSum_def]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [E]
    rw [wordSum_def, Algebra.mul_smul_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    rw [← mul_assoc, comm z, mul_assoc]
  choose g hg using (fun k z => (show ∃ y, π y = E k z from Ideal.Quotient.mk_surjective _))
  have hrep : π f = π (∑ k ∈ Finset.range (B+1), ∑ z ∈ T, g k z) := by
    simp only [expand, map_sum, hg]
  rw [hM n (max_le_iff.mp hn).2 f _ hrep]
  simp only [map_sum, Finsupp.finsetSum_apply]
  have hc (k : ℕ) (z : ℕ × Γ) (hz : z ∈ T) :
      (polyBasis Γ w).repr (g k z) ((L,d),(a,s)) =
        if z.1 = L ∧ z.2 = d ∧ m.degree = k then
          descendantBulkCoefficient (fun j => decide (Odd (w j))) m (C z) else 0 :=
    hN n (max_le_iff.mp hn).1 P hP hvar z.1 z.2 k (C z) (hC z hz) _ (hg k z)
  rw [Finset.sum_eq_single_of_mem m.degree (Finset.mem_range.mpr (Nat.lt_succ_of_le hB))]
  · rw [Finset.sum_eq_single_of_mem (L,d) hT, hc _ _ hT, ite_eq_left ⟨rfl,rfl,rfl⟩]
    intro z hz hne
    rw [hc _ _ hz, ite_eq_right (fun h => hne (Prod.ext h.1 h.2.1))]
  · intro k _ hk
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [hc _ _ hz, ite_eq_right (fun h => hk h.2.2.symm)]

end HodgeAtoms.QRR
