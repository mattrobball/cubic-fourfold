module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map

public section

open scoped DirectSum Classical

namespace HodgeAtoms.BlowupCoefficientRings

/-- Every `z`-free element of the blowup Laurent completion lies in the span of the
images of the monomials `T k`. -/
@[blueprint "zfree_scalar_span"]
theorem blowupLaurentZFree_mem_span_range_polynomialMap_T
    (R : Type) [CommRing R] (r : ℤ)
    (x : (blowupLaurent R r).1)
    (hx : x ∈ blowupLaurentZFree R r) :
    x ∈ Submodule.span R (Set.range fun k : ℤ =>
      (blowupLaurent R r).presentation.polynomialMap (LaurentPolynomial.T k)) := by
  classical
  have key : ∀ {degZ degA : ℤ}, degA ≠ 0 →
      ∀ {K0 : Type} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}
        (p : LaurentCompletionPresentation R degZ degA K0 G) (x : K0),
        (∀ j : ℕ, 0 < j → ∀ k : ℤ, p.coefficient j k x = 0) →
        x ∈ Submodule.span R (Set.range fun k : ℤ =>
          p.polynomialMap (LaurentPolynomial.T k)) := by
    intro degZ degA hdegA0 K0 _ _ G p x hx
    have hzero : ∀ (w : ℤ) (y : G w) (j : ℕ) (k : ℤ), w ≠ (j : ℤ) * degZ + k * degA →
        p.coefficient j k (y : K0) = 0 := by
      intro w y j k hne
      have h := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm y) hne
      rwa [LinearEquiv.apply_symm_apply] at h
    obtain ⟨c, rfl⟩ := p.isInternal.2 x
    have hsum : ∀ (j : ℕ) (k : ℤ), p.coefficient j k (DirectSum.coeAddMonoidHom G c) =
        p.coefficient j k (c ((j : ℤ) * degZ + k * degA) : K0) := by
      intro j k
      conv_lhs => rw [← DirectSum.sum_support_of c]
      rw [map_sum, map_sum,
        Finset.sum_eq_single ((j : ℤ) * degZ + k * degA)]
      · rw [DirectSum.coeAddMonoidHom_of]
      · intro w _ hw
        rw [DirectSum.coeAddMonoidHom_of]
        exact hzero w (c w) j k hw
      · intro hw
        simp only [DFinsupp.notMem_support_iff.1 hw, map_zero]
    have hcomp_pos : ∀ (w : ℤ) (j : ℕ), 0 < j → ∀ k : ℤ,
        p.coefficient j k (c w : K0) = 0 := by
      intro w j hj k
      by_cases hw : w = (j : ℤ) * degZ + k * degA
      · subst hw
        rw [← hsum j k]
        exact hx j hj k
      · exact hzero w (c w) j k hw
    have hT_homog : ∀ k0 : ℤ, ∀ (m : ℤ) (t : ℕ),
        (((LaurentPolynomial.T k0 : LaurentPolynomial (Polynomial R)).coeff m).coeff t ≠ 0) →
        (t : ℤ) * degZ + m * degA = k0 * degA := by
      intro k0 m t hm
      have hm_eq : m = k0 := by
        by_contra hne
        apply hm
        have hne' : k0 ≠ m := fun h => hne h.symm
        simp [LaurentPolynomial.T_apply, hne']
      have ht0 : t = 0 := by
        by_contra hne
        apply hm
        simp [LaurentPolynomial.T_apply, Polynomial.coeff_one, hm_eq, hne]
      subst hm_eq
      subst ht0
      simp
    have hT : ∀ (k0 : ℤ) (j : ℕ) (k : ℤ),
        p.coefficient j k (p.polynomialMap (LaurentPolynomial.T k0)) =
          if j = 0 ∧ k = k0 then 1 else 0 := by
      intro k0 j k
      rw [p.coefficient_polynomialMap_of_homogeneous (k0 * degA)
        (LaurentPolynomial.T k0) (hT_homog k0) j k]
      by_cases h : j = 0 ∧ k = k0
      · obtain ⟨rfl, rfl⟩ := h
        simp [LaurentPolynomial.T_apply]
      · simp only [h, ite_false]
        by_cases hj : j = 0
        · subst hj
          have hkne : k ≠ k0 := fun hk => h ⟨rfl, hk⟩
          have hne : k0 ≠ k := fun hk => hkne hk.symm
          simp [LaurentPolynomial.T_apply, hne]
        · by_cases hk : k0 = k
          · simp [LaurentPolynomial.T_apply, Polynomial.coeff_one, hj, hk]
          · simp [LaurentPolynomial.T_apply, hk]
    have hcomp : ∀ w : ℤ, (c w : K0) ∈ Submodule.span R
        (Set.range fun k : ℤ => p.polynomialMap (LaurentPolynomial.T k)) := by
      intro w
      by_cases hex : ∃ k : ℤ, w = k * degA
      · obtain ⟨k0, hk0⟩ := hex
        have hcoeff_c : ∀ (j : ℕ) (k : ℤ),
            p.coefficient j k (c w : K0) =
              if j = 0 ∧ k = k0 then p.coefficient 0 k0 (c w : K0) else 0 := by
          intro j k
          by_cases h : j = 0 ∧ k = k0
          · obtain ⟨rfl, rfl⟩ := h
            simp
          · simp only [h, ite_false]
            by_cases hj : j = 0
            · subst hj
              have hkne : k ≠ k0 := fun hk => h ⟨rfl, hk⟩
              apply hzero w (c w) 0 k
              simp only [Nat.cast_zero, zero_mul, zero_add]
              intro hw
              apply hkne
              apply mul_right_cancel₀ hdegA0
              rw [← hk0, hw]
            · exact hcomp_pos w j (Nat.pos_of_ne_zero hj) k
        have heq : (c w : K0) = p.coefficient 0 k0 (c w : K0) •
            p.polynomialMap (LaurentPolynomial.T k0) := by
          have hdiff : (c w : K0) - p.coefficient 0 k0 (c w : K0) •
              p.polynomialMap (LaurentPolynomial.T k0) = 0 := by
            apply p.eq_zero_of_coefficient
            intro j k
            rw [map_sub, map_smul, hcoeff_c j k, hT k0 j k]
            by_cases h : j = 0 ∧ k = k0 <;> simp [h, smul_eq_mul]
          exact sub_eq_zero.mp hdiff
        rw [heq]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨k0, rfl⟩
      · have hall : ∀ (j : ℕ) (k : ℤ), p.coefficient j k (c w : K0) = 0 := by
          intro j k
          by_cases hj : j = 0
          · subst hj
            apply hzero w (c w) 0 k
            simp only [Nat.cast_zero, zero_mul, zero_add]
            exact fun hw => hex ⟨k, hw⟩
          · exact hcomp_pos w j (Nat.pos_of_ne_zero hj) k
        have hzc : (c w : K0) = 0 := p.eq_zero_of_coefficient _ hall
        rw [hzc]
        exact Submodule.zero_mem _
    have hsumx : DirectSum.coeAddMonoidHom G c = ∑ w ∈ c.support, (c w : K0) := by
      conv_lhs => rw [← DirectSum.sum_support_of c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [DirectSum.coeAddMonoidHom_of]
    rw [hsumx]
    exact Submodule.sum_mem _ fun w _ => hcomp w
  have hdegA : (if Even r then (-2 : ℤ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  exact key hdegA (blowupLaurent R r).presentation x
    ((mem_blowupLaurentZFree_iff R r x).mp hx)

end HodgeAtoms.BlowupCoefficientRings
