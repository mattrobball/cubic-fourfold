module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Data.Int.Interval

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped DirectSum

set_option autoImplicit false
set_option cleanup.letToHave false

/-- Every coefficient family supported on the homogeneous line `z * 2 + k * degA = w`
in a graded Laurent completion over `ℂ` with `degA < 0` is realized by a homogeneous element. -/
theorem exists_laurentCoefficient (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (w : ℤ) (c : ℕ → ℤ → ℂ),
      (∀ z k, c z k ≠ 0 → (z : ℤ) * 2 + k * degA = w) →
      ∃ x ∈ laur.2.2.2.1 w, ∀ z k,
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k x = c z k := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  intro w c hc
  let G0 := laur.2.2.2.1
  let p := laur.2.2.2.2
  let GL : ℤ → Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) := fun u =>
    { carrier := {f | ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
          (j : ℤ) * 2 + k * degA = u}
      add_mem' := fun {f g} hf hg k j hne => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hne
        by_cases h1 : (f.coeff k).coeff j = 0
        · rw [h1, zero_add] at hne
          exact hg k j hne
        · exact hf k j h1
      zero_mem' := fun k j hne => by simp at hne
      smul_mem' := fun r {f} hf k j hne => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          AddMonoidAlgebra.coeff_smul_apply] at hne
        exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) }
  let IL : ℕ → Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) := fun n =>
    { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
      add_mem' := fun {f g} hf hg k hk => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
      zero_mem' := fun k _ => by simp
      smul_mem' := fun r {f} hf k hk => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] }
  have hIL : Antitone IL := by
    intro a b hab z hz
    exact fun k hk => hz k (lt_of_lt_of_le hk (by exact_mod_cast hab))
  let KL : ∀ u : ℤ, ℕ → Submodule ℂ (GL u) := fun u n => (IL n).comap (GL u).subtype
  have hKL : ∀ u : ℤ, Antitone (KL u) := fun u _ _ hnm => Submodule.comap_mono (hIL hnm)
  let tower (u : ℤ) : TauCeti.ModuleTower ℂ :=
    @TauCeti.ModuleTower.quotients ℂ _ (GL u) _ _ (KL u) (hKL u)
  let classAt (u : ℤ) (n : ℕ) : GL u →ₗ[ℂ] (tower u).obj (Opposite.op n) :=
    @TauCeti.ModuleTower.quotientsπ ℂ _ (GL u) _ _ (KL u) (hKL u) n
  have coeff_apply : ∀ (j : ℕ) (k u : ℤ),
      u = (j : ℤ) * 2 + k * degA →
      ∀ (y : (tower u).lim) (f : GL u),
        y.1 (k.toNat + 1) = classAt u (k.toNat + 1) f →
        p.coefficient j k ((p.degreeEquiv u) y : laur.1) =
          ((f : LaurentPolynomial (Polynomial ℂ)).coeff k).coeff j := by
    intro j k u hu y f hrep
    subst u
    exact p.coefficient_eq j k y f hrep
  have coeff_zero_apply : ∀ (j : ℕ) (k u : ℤ),
      u ≠ (j : ℤ) * 2 + k * degA →
      ∀ (y : (tower u).lim),
        p.coefficient j k ((p.degreeEquiv u) y : laur.1) = 0 := by
    intro j k u hu y
    exact p.coefficient_eq_zero j k u y hu
  let base : ℤ := -((|w| : ℤ) + 1)
  have hbound : ∀ (z : ℕ) (k : ℤ), c z k ≠ 0 → base ≤ k := by
    intro z k hne
    have hdeg : (z : ℤ) * 2 + k * degA = w := hc z k hne
    have hm : 1 ≤ -degA := by omega
    have hz : (0 : ℤ) ≤ (z : ℤ) := Nat.cast_nonneg z
    have hkm : k * (-degA) = -w + 2 * (z : ℤ) := by linarith
    have hge : -w ≤ k * (-degA) := by linarith
    change -((|w| : ℤ) + 1) ≤ k
    by_contra hk
    have hk' : k < -((|w| : ℤ) + 1) := lt_of_not_ge hk
    have hkneg : k < 0 := by
      have habs : (0 : ℤ) ≤ |w| := abs_nonneg w
      omega
    have hle : k * (-degA) ≤ k := by
      have := mul_le_mul_of_nonpos_left hm (le_of_lt hkneg)
      simpa using this
    have hlt : k < -w := by
      have habs : w ≤ |w| := le_abs_self w
      omega
    omega
  let mono (z : ℕ) (k : ℤ) (v : ℂ) : LaurentPolynomial (Polynomial ℂ) :=
    LaurentPolynomial.C (Polynomial.C v * Polynomial.X ^ z) * LaurentPolynomial.T k
  have hcoeff_mono : ∀ (z : ℕ) (k : ℤ) (v : ℂ) (k' : ℤ) (j : ℕ),
      ((mono z k v).coeff k').coeff j = if k' = k ∧ j = z then v else 0 := by
    intro z k v k' j
    dsimp only [mono]
    rw [LaurentPolynomial.coeff_C_mul_T]
    by_cases hk : k = k'
    · subst hk
      rw [ite_eq_left rfl]
      have hp : (Polynomial.C v * Polynomial.X ^ z).coeff j = if j = z then v else 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hj : j = z
        · subst hj; simp
        · simp [hj]
      rw [hp]
      by_cases hj : j = z
      · subst hj; simp
      · simp [hj]
    · have hk' : k' ≠ k := fun h => hk h.symm
      rw [ite_eq_right hk]
      simp [hk']
  let zOf (k : ℤ) : ℕ := if h : ∃ z, c z k ≠ 0 then h.choose else 0
  have zOf_spec : ∀ k, (∃ z, c z k ≠ 0) → c (zOf k) k ≠ 0 := by
    intro k h
    dsimp only [zOf]
    rw [dif_pos h]
    exact h.choose_spec
  have zOf_none : ∀ k, ¬ (∃ z, c z k ≠ 0) → zOf k = 0 := by
    intro k h
    dsimp only [zOf]
    rw [dif_neg h]
  have c_zOf_none : ∀ k, ¬ (∃ z, c z k ≠ 0) → c (zOf k) k = 0 := by
    intro k h
    rw [zOf_none k h]
    by_contra hne
    exact h ⟨0, hne⟩
  let term (k : ℤ) : LaurentPolynomial (Polynomial ℂ) :=
    mono (zOf k) k (c (zOf k) k)
  have term_coeff : ∀ (k k' : ℤ) (j : ℕ),
      ((term k).coeff k').coeff j =
        if k' = k ∧ j = zOf k then c (zOf k) k else 0 := by
    intro k k' j
    exact hcoeff_mono (zOf k) k (c (zOf k) k) k' j
  have term_mem_GL : ∀ k : ℤ, term k ∈ GL w := by
    intro k
    change ∀ (k' : ℤ) (j : ℕ),
      ((term k).coeff k').coeff j ≠ 0 → (j : ℤ) * 2 + k' * degA = w
    intro k' j hne'
    rw [term_coeff k k' j] at hne'
    by_cases hcond : k' = k ∧ j = zOf k
    · rw [ite_eq_left hcond] at hne'
      rcases hcond with ⟨hk', hjk⟩
      rw [hk', hjk]
      exact hc (zOf k) k hne'
    · rw [ite_eq_right hcond] at hne'
      exact absurd rfl hne'
  let F : ℕ → Finset ℤ := fun n => Finset.Ico base (n : ℤ)
  let r : ℕ → GL w := fun n =>
    ⟨∑ k ∈ F n, term k, (GL w).sum_mem fun k hk => term_mem_GL k⟩
  have hFmono : ∀ n : ℕ, F n ⊆ F (n + 1) := by
    intro n k hk
    dsimp only [F] at hk ⊢
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    omega
  have hdiff : ∀ n : ℕ, r (n + 1) - r n ∈ KL w n := by
    intro n
    change ∀ k' : ℤ, k' < (n : ℤ) →
      (((r (n + 1) - r n : GL w) : LaurentPolynomial (Polynomial ℂ)).coeff k') = 0
    intro k' hk'
    have hpoly : ((r (n + 1) - r n : GL w) : LaurentPolynomial (Polynomial ℂ)) =
        ∑ k ∈ F (n + 1) \ F n, term k := by
      have h1 : ((r (n + 1) : GL w) : LaurentPolynomial (Polynomial ℂ)) =
          ∑ k ∈ F (n + 1), term k := rfl
      have h2 : ((r n : GL w) : LaurentPolynomial (Polynomial ℂ)) =
          ∑ k ∈ F n, term k := rfl
      rw [AddSubgroupClass.coe_sub, h1, h2, ← Finset.sum_sdiff_eq_sub (hFmono n)]
    rw [hpoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkne : k ≠ k' := by
      intro heq
      obtain ⟨hkmem1, hkmem2⟩ := Finset.mem_sdiff.mp hk
      have hbase : base ≤ k := by
        have hmem1' : k ∈ Finset.Ico base ((n + 1 : ℕ) : ℤ) := by
          simpa only [F] using hkmem1
        exact (Finset.mem_Ico.mp hmem1').1
      have hkltn : k < (n : ℤ) := by
        rw [heq]
        exact hk'
      apply hkmem2
      dsimp only [F]
      rw [Finset.mem_Ico]
      exact ⟨hbase, hkltn⟩
    have htermzero : (term k).coeff k' = 0 := by
      ext j
      rw [term_coeff k k' j]
      have hcond : ¬ (k' = k ∧ j = zOf k) := fun h => hkne h.1.symm
      rw [if_neg hcond, Polynomial.coeff_zero]
    exact htermzero
  have hcompat : ∀ n : ℕ, (tower w).transition n
      (classAt w (n + 1) (r (n + 1))) = classAt w n (r n) := by
    intro n
    change (tower w).transition n
        (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) (n + 1) (r (n + 1))) =
      TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n (r n)
    rw [TauCeti.ModuleTower.transition_quotientsπ (KL w) (hKL w) n (r (n + 1))]
    exact (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
      (J := KL w) (hJ := hKL w) (n := n) (x := r (n + 1)) (y := r n)).mpr (hdiff n)
  let y : (tower w).lim :=
    ⟨fun n => classAt w n (r n),
      (TauCeti.ModuleTower.mem_lim (F := tower w)).mpr hcompat⟩
  let xG : G0 w := (p.degreeEquiv w) y
  refine ⟨(xG : laur.1), xG.2, ?_⟩
  have hcoeff_r : ∀ (N : ℕ) (k0 : ℤ) (j : ℕ),
      (((r N : GL w).val.coeff k0).coeff j) =
        if k0 ∈ F N then (if j = zOf k0 then c (zOf k0) k0 else 0) else 0 := by
    intro N k0 j
    have hsum : (((r N : GL w).val.coeff k0).coeff j) =
        ∑ k' ∈ F N, (((term k').coeff k0).coeff j) := by
      change ((((∑ k' ∈ F N, term k').coeff k0).coeff j)) = _
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Polynomial.finsetSum_coeff]
    rw [hsum]
    by_cases hkF : k0 ∈ F N
    · rw [if_pos hkF]
      rw [Finset.sum_eq_single k0]
      · have htermk : (((term k0).coeff k0).coeff j) =
            if j = zOf k0 then c (zOf k0) k0 else 0 := by
          rw [term_coeff k0 k0 j]
          simp
        exact htermk
      · intro k' hk' hne
        rw [term_coeff k' k0 j]
        have hcond : ¬ (k0 = k' ∧ j = zOf k') := fun h => hne h.1.symm
        rw [if_neg hcond]
      · intro hnot
        exact absurd hkF hnot
    · rw [if_neg hkF]
      apply Finset.sum_eq_zero
      intro k' hk'
      rw [term_coeff k' k0 j]
      have hne : k0 ≠ k' := by
        intro heq
        apply hkF
        rw [heq]
        exact hk'
      have hcond : ¬ (k0 = k' ∧ j = zOf k') := fun h => hne h.1
      rw [if_neg hcond]
  intro z k
  let N : ℕ := k.toNat + 1
  have hkN : k < (N : ℤ) := by
    dsimp only [N]
    have hk_le : k ≤ (k.toNat : ℤ) := by
      rw [Int.toNat_eq_max]
      exact le_max_left k 0
    omega
  change p.coefficient z k (xG : laur.1) = c z k
  by_cases hw : w = (z : ℤ) * 2 + k * degA
  · have hxcoef : p.coefficient z k (xG : laur.1) =
        (((r N : GL w).val.coeff k).coeff z) := by
      exact coeff_apply z k w hw y (r N) rfl
    rw [hxcoef, hcoeff_r N k z]
    by_cases hkF : k ∈ F N
    · rw [if_pos hkF]
      by_cases hex : ∃ z', c z' k ≠ 0
      · have hspec := zOf_spec k hex
        have hdeg : (zOf k : ℤ) * 2 + k * degA = w := hc (zOf k) k hspec
        have hzeq : z = zOf k := by omega
        rw [if_pos hzeq, ← hzeq]
      · have hcz : c z k = 0 := by
          by_contra hne
          exact hex ⟨z, hne⟩
        have hzof0 := c_zOf_none k hex
        rw [hcz]
        by_cases hzeq : z = zOf k
        · rw [if_pos hzeq]
          exact hzof0
        · rw [if_neg hzeq]
    · rw [if_neg hkF]
      have hcz : c z k = 0 := by
        by_contra hne
        have hb := hbound z k hne
        have hkltbase : k < base := by
          dsimp only [F] at hkF
          by_cases hge : base ≤ k
          · exfalso
            apply hkF
            rw [Finset.mem_Ico]
            exact ⟨hge, hkN⟩
          · exact lt_of_not_ge hge
        omega
      exact hcz.symm
  · have hxcoef : p.coefficient z k (xG : laur.1) = 0 := by
      exact coeff_zero_apply z k w hw y
    have hcz : c z k = 0 := by
      by_contra hne
      have hdeg := hc z k hne
      exact hw hdeg.symm
    rw [hxcoef, hcz]

end HodgeAtoms
