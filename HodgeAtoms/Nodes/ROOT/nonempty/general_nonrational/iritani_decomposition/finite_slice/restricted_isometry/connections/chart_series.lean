module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api

/-!
The slice coefficients of a chart point after the blowup substitution: the exponent in the
exceptional direction becomes a Laurent exponent, and the restriction to the slice commutes with
linear functionals and with a translation at the trivial monomial.
-/

public section

open scoped BigOperators

set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

section restriction

variable {K J M M' : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  (p : K → ZMod 2) (c : K → J →₀ ℂ)

/-- Restriction to the slice commutes with linear maps. -/
theorem finiteSlice_restriction_map (T : M →ₗ[ℂ] M') (f : (J →₀ ℕ) → M) (n : K →₀ ℕ) :
    T (finiteSliceRestrictionCoefficient p c f n) =
      finiteSliceRestrictionCoefficient p c (fun m => T (f m)) n := by
  classical
  rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def, map_sum]
  exact Finset.sum_congr rfl fun m _ => map_smul T _ _

private theorem restriction_sub (f f' : (J →₀ ℕ) → M) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient p c (fun m => f m - f' m) n =
      finiteSliceRestrictionCoefficient p c f n - finiteSliceRestrictionCoefficient p c f' n := by
  classical
  rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
    finiteSliceRestrictionCoefficient_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => smul_sub _ _ _

private theorem restriction_add (f f' : (J →₀ ℕ) → M) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient p c (fun m => f m + f' m) n =
      finiteSliceRestrictionCoefficient p c f n + finiteSliceRestrictionCoefficient p c f' n := by
  classical
  rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
    finiteSliceRestrictionCoefficient_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => smul_add _ _ _

private theorem restriction_const (P : Prop) [Decidable P] (x : M) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient p c (fun m => if P ∧ m = 0 then x else 0) n =
      if P ∧ n = 0 then x else 0 := by
  classical
  by_cases hn : n = 0
  · subst hn
    rw [finiteSliceRestrictionCoefficient_zero]
    exact if_congr (and_congr_right fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) rfl rfl
  · rw [ite_eq_right fun h => hn h.2]
    by_contra h
    obtain ⟨m, -, hd, hm⟩ := finiteSliceRestrictionCoefficient_exists_term p c _ n h
    have h0 : m = 0 := by
      by_contra h0
      exact hm (ite_eq_right fun h => h0 h.2)
    rw [h0, map_zero] at hd
    exact hn ((Finsupp.degree_eq_zero_iff n).mp hd.symm)

/-- Restriction to the slice of a family translated at the trivial monomial. -/
theorem finiteSlice_restriction_shift (T : M →ₗ[ℂ] M') (f : (J →₀ ℕ) → M)
    (P P' : Prop) [Decidable P] [Decidable P'] (x y : M) (n : K →₀ ℕ) :
    T (finiteSliceRestrictionCoefficient p c f n + (if P ∧ n = 0 then x else 0) -
        (if P' ∧ n = 0 then y else 0)) =
      finiteSliceRestrictionCoefficient p c (fun m => T (f m +
        ((if P ∧ m = 0 then x else 0) - (if P' ∧ m = 0 then y else 0)))) n := by
  rw [← finiteSlice_restriction_map p c T, restriction_add, restriction_sub, restriction_const,
    restriction_const, add_sub_assoc]

end restriction

section exponents

variable {A : Type} [AddCommGroup A] (s : ℕ) (stride q : ℤ) (hstride : stride ≠ 0)
  (hs : (s : ℤ) = stride * q)

include hstride hs

/-- The exponents of the blowup substitution over a class without exceptional part. -/
theorem finiteSlice_substitution_exponent (hq : q ≠ 0) (β : A × (Fin 3 → ℤ)) (hβ : β.2 2 = 0)
    (k : ℤ) :
    (q ∣ k → (blowupSubstitutionCoordinates A s).1 (β + (k / q) • (0, ![0, -1, 1])) = β ∧
      (blowupSubstitutionCoordinates A s).2 (β + (k / q) • (0, ![0, -1, 1])) = stride * k) ∧
    ∀ l, (blowupSubstitutionCoordinates A s).2 l = stride * k → q ∣ k := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [Int.mul_ediv_cancel_left _ hq]
    have h := blowupSubstitutionCoordinates_apply A s
      (β + t • ((0 : A), (![0, -1, 1] : Fin 3 → ℤ)))
    refine ⟨h.1.trans (Prod.ext ?_ (funext fun i => ?_)), h.2.trans ?_⟩
    · simp
    · fin_cases i <;> simp [hβ]
    · simp [hβ, hs]
      ring
  · intro l h
    rw [(blowupSubstitutionCoordinates_apply A s l).2, hs, mul_assoc] at h
    exact ⟨l.2 2, (mul_left_cancel₀ hstride h).symm⟩

/-- A point supported on the substituted exponents and equal there to a chart family `f`: its
Laurent exponents are multiples of the stride, and its restriction to the slice is the restriction
of `f` at the exponents with the exceptional direction put back. -/
theorem finiteSlice_chart_series (hq : q ≠ 0)
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    (p : K → ZMod 2) (c : K → J →₀ ℂ) (T : M →ₗ[ℂ] ℂ)
    (f : A × (Fin 3 → ℤ) → (J →₀ ℕ) → M) (pt : (A × (Fin 3 → ℤ)) × ℤ → (J →₀ ℕ) → M)
    (hpt : ∀ l m, pt ((blowupSubstitutionCoordinates A s).1 l,
      (blowupSubstitutionCoordinates A s).2 l) m = f l m)
    (hoff : ∀ l m, l ∉ Set.range (fun x => ((blowupSubstitutionCoordinates A s).1 x,
      (blowupSubstitutionCoordinates A s).2 x)) → pt l m = 0) :
    (∀ β k m, ¬ stride ∣ k → pt (β, k) m = 0) ∧
    ∀ β : A × (Fin 3 → ℤ), β.2 2 = 0 → ∀ (n : K →₀ ℕ) k,
      (if q ∣ k then T (finiteSliceRestrictionCoefficient p c
        (f (β + (k / q) • (0, ![0, -1, 1]))) n) else 0) =
      finiteSliceRestrictionCoefficient p c (fun m => T (pt (β, stride * k) m)) n := by
  classical
  constructor
  · intro β k m hk
    refine hoff _ m ?_
    rintro ⟨l, hl⟩
    refine hk ?_
    have hk' : (blowupSubstitutionCoordinates A s).2 l = k := congrArg Prod.snd hl
    rw [← hk', (blowupSubstitutionCoordinates_apply A s l).2, hs, mul_assoc]
    exact dvd_mul_right _ _
  · intro β hβ n k
    have h := finiteSlice_substitution_exponent s stride q hstride hs hq β hβ k
    by_cases hk : q ∣ k
    · rw [ite_eq_left hk, finiteSlice_restriction_map]
      congr 1
      funext m
      rw [← hpt, (h.1 hk).1, (h.1 hk).2]
    · rw [ite_eq_right hk]
      have h0 : ∀ m, pt (β, stride * k) m = 0 := fun m => hoff _ m (by
        rintro ⟨l, hl⟩
        exact hk (h.2 l (congrArg Prod.snd hl)))
      by_contra h1
      obtain ⟨m, -, -, hm⟩ := finiteSliceRestrictionCoefficient_exists_term p c _ n (Ne.symm h1)
      rw [h0, map_zero] at hm
      exact hm rfl

end exponents

end HodgeAtoms
