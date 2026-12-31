module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

universe u

namespace HodgeAtoms.BlowupCoefficientRings

variable {R : Type u} [CommRing R] {degZ degA : ℤ}
  {K0 : Type u} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}

/-- For `s` in degree `r`, the level-`M` quotient coordinate of its inverse image under the
degree equivalence is zero if and only if every specified coefficient at `Z^j A^k` with
`k < M` vanishes. -/
@[blueprint "HodgeAtoms.BlowupCoefficientRings.LaurentCompletionPresentation.coordinate_eq_zero_iff"]
theorem LaurentCompletionPresentation.coordinate_eq_zero_iff
    (p : LaurentCompletionPresentation R degZ degA K0 G) (r : ℤ) (s : G r) (M : ℕ) :
    ((p.degreeEquiv r).symm s).1 M = 0 ↔
      ∀ (j : ℕ) (k : ℤ), k < (M : ℤ) → p.coefficient j k (s : K0) = 0 := by
  classical
  let c := (p.degreeEquiv r).symm s
  have hc : (p.degreeEquiv r c : K0) = (s : K0) := by
    simp only [c, LinearEquiv.apply_symm_apply]
  constructor
  · intro hM
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (max M 1)
      ((TauCeti.ModuleTower.quotients _ _).limπ (max M 1) c)
    have hrepM := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left M 1) ha
    have hlimM : (TauCeti.ModuleTower.quotients _ _).limπ M c = 0 := by
      rw [TauCeti.ModuleTower.limπ_apply]
      exact hM
    have haπM := hrepM.trans hlimM
    have hamem := LinearMap.mem_ker.2 haπM
    have hamem' := (TauCeti.ModuleTower.ker_quotientsπ _ _ M).le hamem
    have hacoeff : ∀ k : ℤ, k < (M : ℤ) →
        (a : LaurentPolynomial (Polynomial R)).coeff k = 0 :=
      fun k hk => hamem' k hk
    intro j k hk
    by_cases hw : r = (j : ℤ) * degZ + k * degA
    · subst hw
      have hle : k.toNat + 1 ≤ max M 1 := by omega
      have hrepK := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hle ha
      have h := p.coefficient_eq j k c a
        (by rw [← TauCeti.ModuleTower.limπ_apply]; exact hrepK.symm)
      rw [show (p.degreeEquiv _ c : K0) = (s : K0) by
        simp only [c, LinearEquiv.apply_symm_apply]] at h
      rw [h, hacoeff k hk, Polynomial.coeff_zero]
    · have h := p.coefficient_eq_zero j k r c hw
      rwa [hc] at h
  · intro hcoeffs
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (max M 1)
      ((TauCeti.ModuleTower.quotients _ _).limπ (max M 1) c)
    have hrepM := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left M 1) ha
    have hcoeff : ∀ k : ℤ, k < (M : ℤ) →
        (a : LaurentPolynomial (Polynomial R)).coeff k = 0 := by
      intro k hk
      have hle : k.toNat + 1 ≤ max M 1 := by omega
      have hrepK := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hle ha
      ext j
      rw [Polynomial.coeff_zero]
      by_cases hw : r = (j : ℤ) * degZ + k * degA
      · subst hw
        have h := p.coefficient_eq j k c a
          (by rw [← TauCeti.ModuleTower.limπ_apply]; exact hrepK.symm)
        rw [show (p.degreeEquiv _ c : K0) = (s : K0) by
          simp only [c, LinearEquiv.apply_symm_apply]] at h
        exact h.symm.trans (hcoeffs j k hk)
      · by_contra hne
        exact hw (a.2 k j hne).symm
    show c.1 M = 0
    rw [← TauCeti.ModuleTower.limπ_apply, ← hrepM]
    exact LinearMap.mem_ker.1 ((TauCeti.ModuleTower.ker_quotientsπ _ _ M).ge
      (fun k hk => hcoeff k hk))

end HodgeAtoms.BlowupCoefficientRings
