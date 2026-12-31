module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.dual_vectors_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices
import Mathlib.Tactic.Ring

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

/-- The diagonal pairing formula: integrating a product against the cohomology diagonal splits as
a sum over a basis and its Poincaré dual basis. -/
theorem cohomologyForm_mul_eq_sum_dual
    {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (a b : CohomologyRing F) :
    cohomologyForm F (a * b) =
      ∑ e : I, cohomologyForm F (a * φ e) *
        cohomologyForm F (b * dualVectors F φ e) := by
  classical
  let D : ℕ := TopologicalSpace.dim F.over.left
  have hdeg_le : ∀ e : I, deg e ≤ 2 * D := by
    intro e
    by_contra h
    exact φ.ne_zero e (cohomology_eq_zero F (deg e) (by omega) (φ e) (hφ e))
  have hpar : ∀ e : I, (-1 : ℂ) ^ (2 * D - deg e) = (-1 : ℂ) ^ deg e := by
    intro e
    have hle := hdeg_le e
    rcases Nat.even_or_odd (deg e) with he | ho
    · have he' : Even (deg e) := he
      obtain ⟨k, hk⟩ := he
      have heven : Even (2 * D - deg e) := by
        refine ⟨D - k, by omega⟩
      rw [heven.neg_one_pow, he'.neg_one_pow]
    · have ho' : Odd (deg e) := ho
      obtain ⟨k, hk⟩ := ho
      have hodd : Odd (2 * D - deg e) := by
        refine ⟨D - k - 1, by omega⟩
      rw [hodd.neg_one_pow, ho'.neg_one_pow]
  have hdual_sign : ∀ (p : ℕ) (y : CohomologyRing F),
      y ∈ DirectSum.summand ℂ (cohomologyPart F) p → ∀ e : I,
      (-1 : ℂ) ^ deg e * cohomologyForm F (y * dualVectors F φ e) =
        cohomologyForm F (dualVectors F φ e * y) := by
    intro p y hy e
    have hq : dualVectors F φ e ∈ DirectSum.summand ℂ (cohomologyPart F)
        (2 * D - deg e) := dualVectors_mem_summand F φ deg hφ e
    rw [cohomology_mul_koszul F hq hy]
    rcases Nat.even_or_odd (2 * D - deg e) with hqe | hqo
    · have hle := hdeg_le e
      have he : Even (deg e) := by
        have hparq : Even (deg e) ↔ Even (2 * D - deg e) := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨D - k, ?_⟩
            omega
          · rintro ⟨k, hk⟩
            refine ⟨D - k, ?_⟩
            omega
        exact hparq.mpr hqe
      rw [he.neg_one_pow, one_mul, ite_eq_right fun h => ?_, one_smul]
      exact Nat.not_odd_iff_even.mpr hqe ((Int.odd_natCast _).mp h.1)
    · have hle := hdeg_le e
      have heo : Odd (deg e) := by
        have hop : Odd (deg e) ↔ Odd (2 * D - deg e) := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨D - k - 1, ?_⟩
            omega
          · rintro ⟨k, hk⟩
            refine ⟨D - k - 1, ?_⟩
            omega
        exact hop.mpr hqo
      rcases Nat.even_or_odd p with hp | hp
      · have hzero : cohomologyForm F (y * dualVectors F φ e) = 0 :=
          cohomologyForm_eq_zero F (SetLike.mul_mem_graded hy hq) (hp.add_odd hqo)
        rw [map_zsmul, hzero, mul_zero, smul_zero]
      · rw [heo.neg_one_pow,
          ite_eq_left ⟨(Int.odd_natCast _).mpr hqo, (Int.odd_natCast _).mpr hp⟩,
          map_zsmul, neg_one_smul, neg_one_mul]
  have hmain : ∀ (p r : ℕ) (a b : CohomologyRing F),
      a ∈ DirectSum.summand ℂ (cohomologyPart F) p →
      b ∈ DirectSum.summand ℂ (cohomologyPart F) r →
      cohomologyForm F (a * b) =
        ∑ e : I, cohomologyForm F (a * φ e) *
          cohomologyForm F (b * dualVectors F φ e) := by
    intro p r a b ha hb
    have hexp := dual_expansion φ (dualVectors F φ) (cohomologyForm F)
      (cohomologyForm_dual φ) a
    calc
      cohomologyForm F (a * b) =
          cohomologyForm F ((∑ e : I,
            cohomologyForm F (φ e * a) • dualVectors F φ e) * b) := by rw [hexp]
      _ = ∑ e : I, cohomologyForm F (φ e * a) *
            cohomologyForm F (dualVectors F φ e * b) := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      _ = ∑ e : I, cohomologyForm F (a * φ e) *
            cohomologyForm F (b * dualVectors F φ e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have h1 := cohomologyForm_mul_basis φ deg hφ (F := F) ha e
        have h2 := hdual_sign r b hb e
        have hsq : ((-1 : ℂ) ^ deg e) * ((-1 : ℂ) ^ deg e) = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          cohomologyForm F (φ e * a) * cohomologyForm F (dualVectors F φ e * b) =
              (((-1 : ℂ) ^ deg e) * cohomologyForm F (a * φ e)) *
                (((-1 : ℂ) ^ deg e) *
                  cohomologyForm F (b * dualVectors F φ e)) := by rw [h1, h2]
          _ = (((-1 : ℂ) ^ deg e) * ((-1 : ℂ) ^ deg e)) *
                (cohomologyForm F (a * φ e) *
                  cohomologyForm F (b * dualVectors F φ e)) := by ring
          _ = cohomologyForm F (a * φ e) *
                cohomologyForm F (b * dualVectors F φ e) := by rw [hsq, one_mul]
  have hb_all : ∀ (p : ℕ) (a : CohomologyRing F),
      a ∈ DirectSum.summand ℂ (cohomologyPart F) p →
      ∀ b : CohomologyRing F,
        cohomologyForm F (a * b) =
          ∑ e : I, cohomologyForm F (a * φ e) *
            cohomologyForm F (b * dualVectors F φ e) := by
    intro p a ha b
    induction b using cohomology_induction with
    | h0 => simp
    | hadd x y hx hy =>
        rw [mul_add, map_add, hx, hy]
        simp only [add_mul, map_add, mul_add, Finset.sum_add_distrib]
    | hof r b hb => exact hmain p r a b ha hb
  induction a using cohomology_induction with
  | h0 => simp
  | hadd x y hx hy =>
      rw [add_mul, map_add, hx, hy]
      simp only [add_mul, map_add, Finset.sum_add_distrib]
  | hof p a ha => exact hb_all p a ha b

/-- The diagonal pairing formula with an even central factor on the first component, written in
the order in which the factor meets the basis class. -/
theorem cohomologyForm_mul_even_mul_eq_sum_dual
    {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    {p l : ℕ} {a c b : CohomologyRing F}
    (ha : a ∈ DirectSum.summand ℂ (cohomologyPart F) p)
    (hc : c ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l)) :
    cohomologyForm F (a * c * b) =
      ∑ e : I, (-1 : ℂ) ^ deg e * cohomologyForm F (φ e * a * c) *
        cohomologyForm F (b * dualVectors F φ e) := by
  rw [cohomologyForm_mul_eq_sum_dual F φ deg hφ (a * c) b]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := cohomologyForm_mul_basis φ deg hφ (F := F)
    (SetLike.mul_mem_graded ha hc) e
  rw [show φ e * a * c = φ e * (a * c) from mul_assoc _ _ _]
  rw [← h]
  have hsq : ((-1 : ℂ) ^ deg e) * ((-1 : ℂ) ^ deg e) = 1 := by
    rw [← mul_pow]
    norm_num
  have hsq' : ((-1 : ℂ) ^ deg e) *
      ((-1 : ℂ) ^ deg e * cohomologyForm F (a * c * φ e)) =
        cohomologyForm F (a * c * φ e) := by
    rw [← mul_assoc, hsq, one_mul]
  rw [hsq']

end HodgeAtoms.QRR
