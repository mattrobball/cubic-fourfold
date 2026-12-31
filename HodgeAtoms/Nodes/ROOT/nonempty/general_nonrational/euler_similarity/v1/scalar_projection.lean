module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_constant_projection.scalar_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_scalar_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- For any integer `r` and any element `y` of the blowup Laurent scalar ring
`ℂ[z]((a))`, the `z^0 a^k` coefficients of `y` vanish for all sufficiently negative `k`. -/
theorem blowupLaurent_lc_bddBelow (r : ℤ) (y : (blowupLaurent ℂ r).1) :
    ∃ k₀ : ℤ, ∀ k < k₀, (blowupLaurent ℂ r).2.2.2.2.1.2.2 0 k y = 0 := by
  have key : ∀ {degA : ℤ} (_ : degA < 0)
      {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
      (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
      (φ : K0 →ₐ[ℂ] K0)
      (_ : ∀ (s : K0) (j : ℕ) (t : ℤ), p.coefficient j t (φ s) = if j = 0 then p.coefficient 0 t s else 0)
      (y : K0)
      (_ : φ y ∈ Submodule.span ℂ (Set.range fun t : ℤ => p.polynomialMap (LaurentPolynomial.T t))),
      ∃ k₀ : ℤ, ∀ k < k₀, p.coefficient 0 k y = 0 := by
    intro degA hdegA K0 _ _ G p φ hφ y hspan
    have hlc_T : ∀ (t k : ℤ),
        p.coefficient 0 k (p.polynomialMap (LaurentPolynomial.T t)) = if k = t then 1 else 0 := by
      intro t k
      rw [coefficient_polynomialMap hdegA p (LaurentPolynomial.T t) 0 k, LaurentPolynomial.T_apply]
      by_cases hkt : k = t
      · subst hkt; simp
      · have htk : t ≠ k := fun h => hkt h.symm
        simp [hkt, htk]
    have hbdd : ∃ k₀ : ℤ, ∀ k < k₀, p.coefficient 0 k (φ y) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨t, rfl⟩
        refine ⟨t, fun k hk => ?_⟩
        rw [hlc_T t k, ite_eq_right (ne_of_lt hk)]
      · exact ⟨0, fun k _ => map_zero _⟩
      · intro u v _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨min k₁ k₂, fun k hk => ?_⟩
        rw [map_add, hk₁ k (lt_of_lt_of_le hk (min_le_left _ _)),
          hk₂ k (lt_of_lt_of_le hk (min_le_right _ _)), add_zero]
      · intro c u _ ⟨k₁, hk₁⟩
        refine ⟨k₁, fun k hk => ?_⟩
        rw [map_smul, hk₁ k hk, smul_zero]
    obtain ⟨k₀, hk₀⟩ := hbdd
    refine ⟨k₀, fun k hk => ?_⟩
    have h0 := hφ y 0 k
    simp only [↓reduceIte] at h0
    rw [← h0]
    exact hk₀ k hk
  obtain ⟨φ, _, hφ⟩ := blowupLaurent_zeroEval_exists ℂ r
  have hmemZFree : φ y ∈ blowupLaurentZFree ℂ r := by
    rw [mem_blowupLaurentZFree_iff]
    intro j hj k
    rw [hφ y j k, ite_eq_right (Nat.ne_of_gt hj)]
  have hspan := blowupLaurentZFree_mem_span_range_polynomialMap_T ℂ r (φ y) hmemZFree
  have hdegA : (if Even r then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> omega
  exact key hdegA (blowupLaurent ℂ r).presentation φ hφ y hspan

/-- Evaluation at `z = 0` followed by substituting `a = T^(N / 𝔰)` defines a `ℂ`-algebra
homomorphism from the blowup Laurent scalar ring `ℂ[z]((a))` to `LaurentSeries ℂ`. -/
theorem blowupLaurent_toLaurentSeries_exists (r : ℕ) (hr : 2 ≤ r) (N : ℕ) (hN : 0 < N)
    (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N) :
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let m₀ := N / 𝔰
    ∃ f : (blowupLaurent ℂ (r : ℤ)).1 →ₐ[ℂ] LaurentSeries ℂ,
      ∀ u k, (f u).coeff k = if (m₀ : ℤ) ∣ k then
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 (k / (m₀ : ℤ)) u else 0 := by
  have key : ∀ {degA : ℤ} (_ : degA < 0)
      {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
      (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
      (φ : K0 →ₐ[ℂ] K0)
      (_ : ∀ (s : K0) (j : ℕ) (t : ℤ), p.coefficient j t (φ s) = if j = 0 then p.coefficient 0 t s else 0)
      (_ : ∀ u : K0, φ u ∈ Submodule.span ℂ (Set.range fun t : ℤ => p.polynomialMap (LaurentPolynomial.T t)))
      (m₀ : ℕ) (_ : (m₀ : ℤ) ≠ 0),
      ∃ f : K0 →ₐ[ℂ] LaurentSeries ℂ,
        ∀ u k, (f u).coeff k = if (m₀ : ℤ) ∣ k then p.coefficient 0 (k / (m₀ : ℤ)) u else 0 := by
    intro degA hdegA K0 _ _ G p φ hφ hspan_of_zfree m₀ hm₀_ne
    have hlc_T : ∀ (t k : ℤ),
        p.coefficient 0 k (p.polynomialMap (LaurentPolynomial.T t)) = if k = t then 1 else 0 := by
      intro t k
      rw [coefficient_polynomialMap hdegA p (LaurentPolynomial.T t) 0 k, LaurentPolynomial.T_apply]
      by_cases hkt : k = t
      · subst hkt; simp
      · have htk : t ≠ k := fun h => hkt h.symm
        simp [hkt, htk]
    have hsingle_spec : ∀ (t k : ℤ),
        (HahnSeries.single ((m₀ : ℤ) * t) (1 : ℂ)).coeff k =
          if (m₀ : ℤ) ∣ k then
            p.coefficient 0 (k / (m₀ : ℤ)) (p.polynomialMap (LaurentPolynomial.T t))
          else 0 := by
      intro t k
      rw [HahnSeries.coeff_single, hlc_T t (k / (m₀ : ℤ))]
      by_cases hkt : k = (m₀ : ℤ) * t
      · subst hkt
        rw [ite_eq_left rfl, ite_eq_left (Int.dvd_mul_right (m₀ : ℤ) t),
          Int.mul_ediv_cancel_left t hm₀_ne, ite_eq_left rfl]
      · rw [ite_eq_right hkt]
        split_ifs with hd hdivEq
        · exfalso
          apply hkt
          calc
            k = (m₀ : ℤ) * (k / (m₀ : ℤ)) := (Int.mul_ediv_cancel' hd).symm
            _ = (m₀ : ℤ) * t := by rw [hdivEq]
        · rfl
        · rfl
    have hex_span : ∀ u ∈ Submodule.span ℂ (Set.range fun t : ℤ =>
        p.polynomialMap (LaurentPolynomial.T t)),
        ∃ s : LaurentSeries ℂ, ∀ k : ℤ, s.coeff k =
          if (m₀ : ℤ) ∣ k then p.coefficient 0 (k / (m₀ : ℤ)) u else 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨t, rfl⟩
        exact ⟨HahnSeries.single ((m₀ : ℤ) * t) (1 : ℂ), hsingle_spec t⟩
      · refine ⟨0, fun k => ?_⟩
        rw [HahnSeries.coeff_zero, map_zero, ite_self]
      · intro x y _ _ ⟨sx, hsx⟩ ⟨sy, hsy⟩
        refine ⟨sx + sy, fun k => ?_⟩
        rw [HahnSeries.coeff_add, hsx k, hsy k, map_add]
        split_ifs <;> simp
      · intro c x _ ⟨sx, hsx⟩
        refine ⟨c • sx, fun k => ?_⟩
        rw [HahnSeries.coeff_smul, hsx k, map_smul]
        split_ifs <;> simp
    have hex : ∀ u : K0,
        ∃ s : LaurentSeries ℂ, ∀ k : ℤ, s.coeff k =
          if (m₀ : ℤ) ∣ k then p.coefficient 0 (k / (m₀ : ℤ)) u else 0 := by
      intro u
      obtain ⟨s, hs⟩ := hex_span (φ u) (hspan_of_zfree u)
      refine ⟨s, fun k => ?_⟩
      rw [hs k]
      have h0 := hφ u 0 (k / (m₀ : ℤ))
      simp only [↓reduceIte] at h0
      rw [h0]
    let fFun : K0 → LaurentSeries ℂ := fun u => (hex u).choose
    have hf_spec : ∀ u k, (fFun u).coeff k =
        if (m₀ : ℤ) ∣ k then p.coefficient 0 (k / (m₀ : ℤ)) u else 0 :=
      fun u => (hex u).choose_spec
    have hf_eq : ∀ {u : K0} {s : LaurentSeries ℂ},
        (∀ k, s.coeff k = if (m₀ : ℤ) ∣ k then p.coefficient 0 (k / (m₀ : ℤ)) u else 0) →
        fFun u = s := by
      intro u s hs
      ext k
      rw [hf_spec u k, hs k]
    have hf_T : ∀ t : ℤ,
        fFun (p.polynomialMap (LaurentPolynomial.T t)) =
          HahnSeries.single ((m₀ : ℤ) * t) (1 : ℂ) :=
      fun t => hf_eq (hsingle_spec t)
    have hf_zero : fFun 0 = 0 := by
      apply hf_eq
      intro k
      rw [HahnSeries.coeff_zero, map_zero, ite_self]
    have hf_add : ∀ x y, fFun (x + y) = fFun x + fFun y := by
      intro x y
      apply hf_eq
      intro k
      rw [HahnSeries.coeff_add, hf_spec x k, hf_spec y k, map_add]
      split_ifs <;> simp
    have hf_smul : ∀ (c : ℂ) x, fFun (c • x) = c • fFun x := by
      intro c x
      apply hf_eq
      intro k
      rw [HahnSeries.coeff_smul, hf_spec x k, map_smul]
      split_ifs <;> simp
    have hf_one : fFun 1 = 1 := by
      have h1 : (1 : K0) = p.polynomialMap (LaurentPolynomial.T 0) := by
        rw [LaurentPolynomial.T_zero, map_one]
      rw [h1, hf_T 0, mul_zero, HahnSeries.single_zero_one]
    have hf_phi : ∀ u, fFun (φ u) = fFun u := by
      intro u
      ext k
      rw [hf_spec (φ u) k, hf_spec u k]
      have h0 := hφ u 0 (k / (m₀ : ℤ))
      simp only [↓reduceIte] at h0
      rw [h0]
    have hf_mul_span : ∀ u ∈ Submodule.span ℂ (Set.range fun t : ℤ =>
          p.polynomialMap (LaurentPolynomial.T t)),
        ∀ v ∈ Submodule.span ℂ (Set.range fun t : ℤ =>
          p.polynomialMap (LaurentPolynomial.T t)),
        fFun (u * v) = fFun u * fFun v := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨t₁, rfl⟩ v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨t₂, rfl⟩
          rw [← map_mul, ← LaurentPolynomial.T_add, hf_T (t₁ + t₂), hf_T t₁, hf_T t₂,
            HahnSeries.single_mul_single, mul_add, mul_one]
        · rw [mul_zero, hf_zero, mul_zero]
        · intro v₁ v₂ _ _ ih₁ ih₂
          rw [mul_add, hf_add, ih₁, ih₂, hf_add, mul_add]
        · intro c v₁ _ ih
          rw [mul_smul_comm, hf_smul, ih, hf_smul,
            ← HahnSeries.single_zero_mul_eq_smul, ← HahnSeries.single_zero_mul_eq_smul, mul_left_comm]
      · intro v _
        rw [zero_mul, hf_zero, zero_mul]
      · intro u₁ u₂ _ _ ih₁ ih₂ v hv
        rw [add_mul, hf_add, ih₁ v hv, ih₂ v hv, hf_add, add_mul]
      · intro c u₁ _ ih v hv
        rw [smul_mul_assoc, hf_smul, ih v hv, hf_smul,
          ← HahnSeries.single_zero_mul_eq_smul, ← HahnSeries.single_zero_mul_eq_smul, mul_assoc]
    have hf_mul : ∀ x y, fFun (x * y) = fFun x * fFun y := by
      intro x y
      rw [← hf_phi (x * y), map_mul, hf_mul_span (φ x) (hspan_of_zfree x) (φ y) (hspan_of_zfree y),
        hf_phi x, hf_phi y]
    refine ⟨{
      toFun := fFun
      map_one' := hf_one
      map_mul' := hf_mul
      map_zero' := hf_zero
      map_add' := hf_add
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, hf_smul, hf_one,
          ← HahnSeries.single_zero_mul_eq_smul, mul_one, LaurentSeries.algebraMap_apply,
          HahnSeries.C_apply]
    }, hf_spec⟩
  let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
  let m₀ := N / 𝔰
  have hev : Even (r : ℤ) ↔ Even r := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.toNat, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by omega⟩
  have h𝔰_eq : 𝔰 = if Even r then r - 1 else 2 * (r - 1) := by
    change ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) = _
    unfold ramificationIndex
    by_cases h : Even r
    · simp only [hev.mpr h, h, ↓reduceIte]
      omega
    · simp only [mt hev.mp h, h, ↓reduceIte]
      omega
  have h𝔰_pos : 0 < 𝔰 := by
    rw [h𝔰_eq]
    split_ifs <;> omega
  have h𝔰_dvd : 𝔰 ∣ N := by
    rwa [h𝔰_eq]
  have hm₀_pos : 0 < m₀ := Nat.div_pos (Nat.le_of_dvd hN h𝔰_dvd) h𝔰_pos
  have hm₀_ne : (m₀ : ℤ) ≠ 0 := by omega
  obtain ⟨φ, _, hφ⟩ := blowupLaurent_zeroEval_exists ℂ (r : ℤ)
  have hspan_of_zfree : ∀ u : (blowupLaurent ℂ (r : ℤ)).1,
      φ u ∈ Submodule.span ℂ (Set.range fun t : ℤ =>
        (blowupLaurent ℂ (r : ℤ)).presentation.polynomialMap (LaurentPolynomial.T t)) := by
    intro u
    apply blowupLaurentZFree_mem_span_range_polynomialMap_T ℂ (r : ℤ) (φ u)
    rw [mem_blowupLaurentZFree_iff]
    intro j hj k
    rw [hφ u j k, ite_eq_right (Nat.ne_of_gt hj)]
  have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> omega
  exact key hdegA (blowupLaurent ℂ (r : ℤ)).presentation φ hφ hspan_of_zfree m₀ hm₀_ne

end HodgeAtoms
