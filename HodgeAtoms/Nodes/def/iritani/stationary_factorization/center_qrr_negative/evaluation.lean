module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.operator_coordinates
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.words.series
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)

/-- Expand the Novikov sum of inverse-lambda polynomials in the stage basis. -/
theorem stage_sum_aeval (n : ℕ) (D : Finset Γ) (F : Γ → Polynomial ℂ) :
    let π := Ideal.Quotient.mkₐ ℂ (filtration ω w pos n)
    ∑ d ∈ D, π (polyMonomial Γ w 0 d) * Polynomial.aeval (stageLambda ω w pos n 1) (F d) =
      ∑ z ∈ Finset.range (n+1) ×ˢ D, π (polyMonomial Γ w z.1 z.2) *
        algebraMap ℂ (Stage ω w pos n) ((F z.2).coeff z.1) := by
  intro π
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he (p : Polynomial ℂ) :
      Polynomial.aeval (stageLambda ω w pos n 1) p =
        ∑ k ∈ Finset.range (n+1), p.coeff k • stageLambda ω w pos n k := by
    conv_lhs => rw [p.as_sum_range' (n+1+p.natDegree) (by omega), map_sum]
    simp only [aeval_monomial_stageLambda]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [stageLambda_eq_zero ω w pos n k (by omega), smul_zero]
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change π (polyMonomial Γ w 0 d) * ((F d).coeff k • π (polyMonomial Γ w k 0)) =
    π (polyMonomial Γ w k d) * algebraMap ℂ (Stage ω w pos n) ((F d).coeff k)
  rw [Algebra.mul_smul_comm, ← map_mul, polyMonomial_mul, zero_add, add_zero,
    Algebra.smul_def, Algebra.commutes]

/-- Extract the descendant coefficient directly from a word series whose
evaluations are Novikov sums of polynomials in inverse lambda. -/
theorem wordSeries_aeval_coordinate [Fintype J]
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (L : ℕ) (d : Γ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      let π := Ideal.Quotient.mkₐ ℂ (filtration ω w pos n)
      ∀ (P : ZMod 2 → AddSubgroup (Stage ω w pos n)), IsSuperParity P →
      (∀ j, π (polyVar Γ w j) ∈ P (w j)) →
      ∀ (D : Finset Γ) (B : ℕ) (C : Γ → List J → Polynomial ℂ),
      d ∈ D → m.degree ≤ B →
      (∀ e ∈ D, ∀ (r : ℕ) (v : Fin r → J) (σ : Equiv.Perm (Fin r)),
        C e (List.ofFn (v ∘ σ)) = (bulkKoszulSign (w ∘ v) σ : ℂ) • C e (List.ofFn v)) →
      ∀ f : Poly Γ w, π f = wordSeries w B
        (fun _ v => ∑ e ∈ D, π (polyMonomial Γ w 0 e) *
          Polynomial.aeval (stageLambda ω w pos n 1) (C e (List.ofFn v)))
        (fun j => π (polyVar Γ w j)) →
      (polyBasis Γ w).repr f ((L,d),(a,s)) =
        descendantBulkCoefficient (fun j => decide (Odd (w j))) m
          (fun l => (C d l).coeff L) := by
  obtain ⟨N,hN⟩ := wordSeries_stage_coordinate ω w pos hω hω0 L d m a s ha hs
  refine ⟨max N L, ?_⟩
  intro n hn π P hP hv D B C hd hB hC f hf
  refine hN n (max_le_iff.mp hn).1 P hP hv (Finset.range (n+1) ×ˢ D) B
    (fun z l => (C z.2 l).coeff z.1)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le_iff.mp hn).2),hd⟩)
    hB ?_ f ?_
  · intro z hz r v σ
    rw [hC z.2 (Finset.mem_product.mp hz).2 r v σ, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  · rw [hf]
    refine congrArg (fun F => wordSeries w B F (fun j => π (polyVar Γ w j))) ?_
    funext r v
    exact stage_sum_aeval ω w pos n D (fun e => C e (List.ofFn v))

end HodgeAtoms.QRR
