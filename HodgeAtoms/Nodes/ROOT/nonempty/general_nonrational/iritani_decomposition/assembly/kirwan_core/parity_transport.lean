module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_signs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_parity

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A substitution preserving generator parity transports exterior support on all columns. -/
theorem kirwanSubstitution_parity
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f g : M →+ ℤ} {w v : M →+ ℝ}
    {d t : {a : ℕ // 0 < a} → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let coeffD (x : coneBulkCompletedAlgebra D) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
        (p : ℕ) (n : ℤ) : ℂ :=
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient D c mb x)
    let coeffE (x : coneBulkCompletedAlgebra E) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (t a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (t a)})
        (p : ℕ) (n : ℤ) : ℂ :=
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient E c mb x)
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
      (∀ x, σ (laurentConeBulkScalar du laur M f w d D x) =
        laurentConeBulkScalar du laur M g v t E x) →
      (∀ k, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k) →
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero D m x → ConeBulkTruncationZero E n (σ x)) →
      (∀ a c mb p n, coeffE (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)) c mb p n ≠ 0 →
        p = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2)) →
      ∀ (x : coneBulkCompletedAlgebra D) (b : ZMod 2),
        (∀ c mb p n, coeffD x c mb p n ≠ 0 → (mb.2.card : ZMod 2) = b) →
        ∀ c mb, coneBulkCoefficient E c mb (σ x) ≠ 0 → (mb.2.card : ZMod 2) = b := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro coeffD coeffE σ hscalar hcurve htrun hbulk x b hx c mb hne
  obtain ⟨reflect, hreflectG, hreflectC, -, -⟩ := laurentScalarReflection_exists du laur
  obtain ⟨ZD, -, hZD, -⟩ := znegLM_exists laur D reflect hreflectG hreflectC
  obtain ⟨ZE, -, hZE, -⟩ := znegLM_exists laur E reflect hreflectG hreflectC
  obtain ⟨PD, -, hPD, -⟩ := parityLM_exists laur D
  obtain ⟨PE, -, hPE, -⟩ := parityLM_exists laur E
  have h := (coneBulkMap_signs hdu laur D E σ hscalar hcurve htrun hbulk ZD PD ZE PE
    hZD hPD hZE hPE x).2
  have hs := coneBulk_parity_eq_smul_of_coeff laur D PD hPD x b.val 0 (by
    intro a m z k hn
    rw [Nat.cast_zero, add_zero, ZMod.natCast_zmod_val]
    exact hx a m z k hn)
  rw [hs, Nat.add_zero, map_smul] at h
  have hex : ∃ z k, coeffE (σ x) c mb z k ≠ 0 := by
    by_contra! hh
    exact hne (laur.presentation.eq_zero_of_coefficient _ hh)
  obtain ⟨z,k,hk⟩ := hex
  have hsign : (-1 : ℂ) ^ mb.2.card = (-1 : ℂ) ^ b.val := by
    apply mul_right_cancel₀ hk
    have he := hPE (σ x) c mb z k
    rw [← h, map_smul, map_smul, smul_eq_mul] at he
    exact he.symm
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  rw [neg_one_pow_eq_pow_mod_two mb.2.card] at hsign
  have hb := b.val_lt
  have hm := Nat.mod_lt mb.2.card (by decide : 0 < 2)
  rcases (show mb.2.card % 2 = 0 ∨ mb.2.card % 2 = 1 by omega) with h0 | h0 <;>
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h1 | h1 <;>
      first | exact h0.trans h1.symm | norm_num [h0, h1] at hsign

end HodgeAtoms
