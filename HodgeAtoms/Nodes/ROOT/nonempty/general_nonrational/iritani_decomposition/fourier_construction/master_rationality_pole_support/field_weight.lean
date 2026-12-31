module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.field_coaction

public section

namespace HodgeAtoms

variable {K : Type*} [Field K]

/-- Subtraction of the value at infinity cancels the top term. For a
nonconstant function the remainder cannot still have degree zero. -/
theorem ratFunc_intDegree_add_neg_lead_ne_zero (f : RatFunc K)
    (hdeg : f.intDegree = 0) (hn : ∀ c, f ≠ RatFunc.C c) :
    (f + RatFunc.C (-ratFuncLeadCoeff f)).intDegree ≠ 0 := by
  have hne : f + RatFunc.C (-ratFuncLeadCoeff f) ≠ 0 := by
    rw [map_neg, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr (hn _)
  have hnz := RatFunc.num_mul_denom_add_denom_mul_num_ne_zero hne
  rw [RatFunc.intDegree_add hne]
  simp only [RatFunc.denom_C, RatFunc.num_C, mul_one] at hnz ⊢
  intro h
  rw [RatFunc.intDegree] at hdeg
  have h₁ : f.num.natDegree = f.denom.natDegree := by omega
  have h₂ : (f.num + f.denom * Polynomial.C (-ratFuncLeadCoeff f)).natDegree =
      f.denom.natDegree := by omega
  have hl := ratFuncLeadCoeff_algebraMap_div (p := f.num) f.denom_ne_zero
  rw [RatFunc.num_div_denom] at hl
  apply Polynomial.leadingCoeff_ne_zero.mpr hnz
  rw [← Polynomial.coeff_natDegree, h₂, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    Polynomial.coeff_natDegree, ← h₁, Polynomial.coeff_natDegree, hl,
    mul_neg, mul_div_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero),
    add_neg_cancel]

/-- A rational multiplicative-group action moving some function admits a
nonzero semi-invariant of nonzero integral weight. -/
theorem exists_weight_of_nonconstant_fieldCoaction
    (Φ : K →+* RatFunc K)
    (hact : ∀ x, ratFuncSubstMul (Φ x) = ratFuncLiftCoeff Φ (Φ x))
    (h : K) (hn : ∀ c, Φ h ≠ RatFunc.C c) :
    ∃ (g : K) (b : ℤ), g ≠ 0 ∧ b ≠ 0 ∧ Φ g = RatFunc.C g * RatFunc.X ^ b := by
  have lead (x : K) (hx : Φ x ≠ 0) :
      Φ (ratFuncLeadCoeff (Φ x)) =
        RatFunc.C (ratFuncLeadCoeff (Φ x)) * RatFunc.X ^ (Φ x).intDegree := by
    rw [← ratFuncLeadCoeff_liftCoeff Φ hx, ← hact]
    exact ratFuncLeadCoeff_substMul (Units.mk0 _ hx)
  have hex : ∃ x : K, (Φ x).intDegree ≠ 0 := by
    by_cases hd : (Φ h).intDegree = 0
    · have hz : Φ h ≠ 0 := by simpa using hn 0
      have he := lead h hz
      rw [hd, zpow_zero, mul_one] at he
      refine ⟨h + -ratFuncLeadCoeff (Φ h), ?_⟩
      rw [map_add, map_neg, he, ← map_neg]
      exact ratFunc_intDegree_add_neg_lead_ne_zero _ hd hn
    · exact ⟨h, hd⟩
  obtain ⟨x, hx⟩ := hex
  have hne : Φ x ≠ 0 := fun he => hx (by rw [he, RatFunc.intDegree_zero])
  refine ⟨_, _, ?_, hx, lead x hne⟩
  have hl := ratFuncLeadCoeff_algebraMap_div (p := (Φ x).num) (Φ x).denom_ne_zero
  rw [RatFunc.num_div_denom] at hl
  rw [hl]
  exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hne))
    (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero (Φ x)))

end HodgeAtoms
