module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Extraction of the `z^k` coefficient on the graded Laurent scalar algebra `R[z]((a))`: an
`R`-linear map lowering degree by `2k` whose `z^j a^t` coefficient is the `z^k a^t` coefficient
of its input when `j = 0` and zero otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.scalar_extract"]
theorem blowupLaurent_scalarExtract_exists (R : Type) [CommRing R] (r : ℤ) (k : ℕ) :
    ∃ φ : (blowupLaurent R r).1 →ₗ[R] (blowupLaurent R r).1,
      (∀ (w : ℤ) (s : (blowupLaurent R r).1), s ∈ (blowupLaurent R r).2.2.2.1 w →
        φ s ∈ (blowupLaurent R r).2.2.2.1 (w + -(2 * (k : ℤ)))) ∧
      ∀ (s : (blowupLaurent R r).1) (j : ℕ) (t : ℤ),
        (blowupLaurent R r).2.2.2.2.1.2.2 j t (φ s) =
          if j = 0 then (blowupLaurent R r).2.2.2.2.1.2.2 k t s else 0 := by
  classical
  let degA : ℤ := if Even r then -2 else -1
  let GLw : ℤ → Submodule R (LaurentPolynomial (Polynomial R)) := fun w =>
    { carrier := {f | ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
          (j : ℤ) * 2 + k * degA = w}
      add_mem' := fun {f g} hf hg k j hne => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hne
        by_cases h1 : (f.coeff k).coeff j = 0
        · rw [h1, zero_add] at hne; exact hg k j hne
        · exact hf k j h1
      zero_mem' := fun k j hne => by simp at hne
      smul_mem' := fun r {f} hf k j hne => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          AddMonoidAlgebra.coeff_smul_apply] at hne
        exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) }
  let IL : ℕ → Submodule R (LaurentPolynomial (Polynomial R)) := fun n =>
    { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
      add_mem' := fun {f g} hf hg k hk => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
      zero_mem' := fun k _ => by simp
      smul_mem' := fun r {f} hf k hk => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] }
  have hIL : Antitone IL := fun _ _ hnm _ hx k hk =>
    hx k (lt_of_lt_of_le hk (Nat.cast_le.mpr hnm))
  let KL : ∀ w : ℤ, ℕ → Submodule R (GLw w) := fun w n => (IL n).comap (GLw w).subtype
  have hKL : ∀ w : ℤ, Antitone (KL w) := fun w _ _ hnm => Submodule.comap_mono (hIL hnm)
  have hGLmem : ∀ (w : ℤ) (f : LaurentPolynomial (Polynomial R)),
      f ∈ GLw w ↔ ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
        (j : ℤ) * 2 + k * degA = w := fun w f => Iff.rfl
  have hILmem : ∀ (n : ℕ) (f : LaurentPolynomial (Polynomial R)),
      f ∈ IL n ↔ ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0 := fun n f => Iff.rfl
  -- Project each coefficient polynomial to the constant polynomial of its `k`-th coefficient.
  let Pc : Polynomial R →ₗ[R] Polynomial R :=
    { toFun := fun q => Polynomial.C (q.coeff k)
      map_add' := fun q1 q2 => by simp
      map_smul' := fun a q => by simp }
  have hPc : ∀ q : Polynomial R, Pc q = Polynomial.C (q.coeff k) := fun q => rfl
  let Θ : LaurentPolynomial (Polynomial R) →ₗ[R] LaurentPolynomial (Polynomial R) :=
    { toFun := AddMonoidAlgebra.map Pc.toAddMonoidHom
      map_add' := fun f g => AddMonoidAlgebra.map_add _ _ _
      map_smul' := fun a f => by
        ext t
        simp [AddMonoidAlgebra.coeff_map, hPc] }
  have hΘ : ∀ (f : LaurentPolynomial (Polynomial R)) (t : ℤ),
      (Θ f).coeff t = Polynomial.C ((f.coeff t).coeff k) := by
    intro f t
    show (AddMonoidAlgebra.map Pc.toAddMonoidHom f).coeff t = _
    rw [AddMonoidAlgebra.coeff_map]
    simp [Finsupp.mapRange_apply, hPc]
  have hΘcoeff : ∀ (f : LaurentPolynomial (Polynomial R)) (t : ℤ) (j : ℕ),
      ((Θ f).coeff t).coeff j = if j = 0 then (f.coeff t).coeff k else 0 := by
    intro f t j
    rw [hΘ]
    simp [Polynomial.coeff_C]
  have hΘmem : ∀ (w : ℤ) (f : GLw w), Θ (f : LaurentPolynomial (Polynomial R)) ∈
      GLw (w + -(2 * (k : ℤ))) := by
    intro w f
    rw [hGLmem]
    intro t j hne
    rw [hΘcoeff] at hne
    split_ifs at hne with hj
    · subst hj
      have hfdeg := (hGLmem w (f : LaurentPolynomial (Polynomial R))).mp f.2 t k hne
      linear_combination hfdeg
    · exact absurd rfl hne
  let ψGL : ∀ w : ℤ, GLw w →ₗ[R] GLw (w + -(2 * (k : ℤ))) := fun w =>
    LinearMap.codRestrict (GLw (w + -(2 * (k : ℤ)))) (Θ.comp (GLw w).subtype) (hΘmem w)
  have hψGLcoe : ∀ (w : ℤ) (f : GLw w),
      ((ψGL w f) : LaurentPolynomial (Polynomial R)) =
        Θ (f : LaurentPolynomial (Polynomial R)) := fun w f => rfl
  have hfilt : ∀ (w : ℤ) (n : ℕ), KL w n ≤
      Submodule.comap (ψGL w) (KL (w + -(2 * (k : ℤ))) n) := by
    intro w n f hf
    have hfIL : ∀ t : ℤ, t < (n : ℤ) →
        ((f : GLw w) : LaurentPolynomial (Polynomial R)).coeff t = 0 :=
      (hILmem n _).mp hf
    show Θ (f : LaurentPolynomial (Polynomial R)) ∈ IL n
    rw [hILmem]
    intro t ht
    rw [hΘ, hfIL t ht]
    simp
  let p := (blowupLaurent R r).2.2.2.2
  let φdeg : ∀ w : ℤ, (blowupLaurent R r).2.2.2.1 w →ₗ[R]
      (blowupLaurent R r).2.2.2.1 (w + -(2 * (k : ℤ))) := fun w =>
    (LaurentCompletionPresentation.degreeEquiv p (w + -(2 * (k : ℤ)))).toLinearMap.comp
      ((TauCeti.ModuleTower.limQuotientsMap (hKL w) (hKL (w + -(2 * (k : ℤ)))) (ψGL w)
        (fun n => ⟨n, hfilt w n⟩)).comp
          (LaurentCompletionPresentation.degreeEquiv p w).symm.toLinearMap)
  have hseq : ∀ (w : ℤ) (x : (blowupLaurent R r).2.2.2.1 w) (n : ℕ) (b : GLw w),
      (TauCeti.ModuleTower.quotientsπ (KL w) (hKL w) n) b =
        ((LaurentCompletionPresentation.degreeEquiv p w).symm x).1 n →
      ((LaurentCompletionPresentation.degreeEquiv p (w + -(2 * (k : ℤ)))).symm
          (φdeg w x)).1 n =
        (TauCeti.ModuleTower.quotientsπ (KL (w + -(2 * (k : ℤ))))
          (hKL (w + -(2 * (k : ℤ)))) n) (ψGL w b) := by
    intro w x n b hb
    show ((LaurentCompletionPresentation.degreeEquiv p (w + -(2 * (k : ℤ)))).symm
        (((LaurentCompletionPresentation.degreeEquiv p (w + -(2 * (k : ℤ)))).toLinearMap.comp
          ((TauCeti.ModuleTower.limQuotientsMap (hKL w) (hKL (w + -(2 * (k : ℤ)))) (ψGL w)
            (fun n => ⟨n, hfilt w n⟩)).comp
              (LaurentCompletionPresentation.degreeEquiv p w).symm.toLinearMap)) x)).1 n = _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rw [← TauCeti.ModuleTower.limπ_apply]
    exact TauCeti.ModuleTower.limπ_limQuotientsMap (R := R) (M := GLw w) (J := KL w)
      (S := R) (τ := RingHom.id R) (N := GLw (w + -(2 * (k : ℤ))))
      (J' := KL (w + -(2 * (k : ℤ)))) (hKL w) (hKL (w + -(2 * (k : ℤ)))) (ψGL w)
      (fun n => ⟨n, hfilt w n⟩) (hfilt w n)
      (x := (LaurentCompletionPresentation.degreeEquiv p w).symm x) (b := b)
      (by rw [TauCeti.ModuleTower.limπ_apply]; exact hb)
  have coeff_eq_gen : ∀ (v : ℤ) (jj : ℕ) (tt : ℤ)
      (z : (blowupLaurent R r).2.2.2.1 v) (b : GLw v),
      v = (jj : ℤ) * 2 + tt * degA →
      (TauCeti.ModuleTower.quotientsπ (KL v) (hKL v) (tt.toNat + 1)) b =
        ((LaurentCompletionPresentation.degreeEquiv p v).symm z).1 (tt.toNat + 1) →
      LaurentCompletionPresentation.coefficient p jj tt (z : (blowupLaurent R r).1) =
        ((b : LaurentPolynomial (Polynomial R)).coeff tt).coeff jj := by
    intro v jj tt z b hv hb
    subst hv
    have h := LaurentCompletionPresentation.coefficient_eq p jj tt
      ((LaurentCompletionPresentation.degreeEquiv p ((jj : ℤ) * 2 + tt * degA)).symm z)
      b hb.symm
    rwa [LinearEquiv.apply_symm_apply] at h
  have hcoeffφ : ∀ (w : ℤ) (y : (blowupLaurent R r).2.2.2.1 w) (j : ℕ) (t : ℤ),
      LaurentCompletionPresentation.coefficient p j t ((φdeg w y) : (blowupLaurent R r).1) =
        if j = 0 then LaurentCompletionPresentation.coefficient p k t
          (y : (blowupLaurent R r).1) else 0 := by
    intro w y j t
    by_cases hw : w + -(2 * (k : ℤ)) = (j : ℤ) * 2 + t * degA
    · obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (t.toNat + 1)
        (((LaurentCompletionPresentation.degreeEquiv p w).symm y).1 (t.toNat + 1))
      have h2 := coeff_eq_gen (w + -(2 * (k : ℤ))) j t (φdeg w y) (ψGL w b) hw
        (hseq w y (t.toNat + 1) b hb).symm
      rw [h2, hψGLcoe, hΘcoeff]
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hwk : w = (k : ℤ) * 2 + t * degA := by linear_combination hw
        have h0 := coeff_eq_gen w k t y b hwk hb
        rw [h0]
      · rw [ite_eq_right hj, ite_eq_right hj]
    · have h1 := LaurentCompletionPresentation.coefficient_eq_zero p j t
        (w + -(2 * (k : ℤ)))
        ((LaurentCompletionPresentation.degreeEquiv p (w + -(2 * (k : ℤ)))).symm
          (φdeg w y)) hw
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [h1]
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left rfl]
        have hwk : w ≠ (k : ℤ) * 2 + t * degA := by
          intro hkw
          apply hw
          linear_combination hkw
        have h0 := LaurentCompletionPresentation.coefficient_eq_zero p k t w
          ((LaurentCompletionPresentation.degreeEquiv p w).symm y) hwk
        rw [LinearEquiv.apply_symm_apply] at h0
        exact h0.symm
      · rw [ite_eq_right hj]
  -- Assemble the homogeneous maps over the internal direct sum.
  let equivDS : (⨁ w : ℤ, (blowupLaurent R r).2.2.2.1 w) ≃ₗ[R] (blowupLaurent R r).1 :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (LaurentCompletionPresentation.isInternal p)
  let φlin : (blowupLaurent R r).1 →ₗ[R] (blowupLaurent R r).1 :=
    (DirectSum.toModule R ℤ _ (fun w =>
      ((blowupLaurent R r).2.2.2.1 (w + -(2 * (k : ℤ)))).subtype.comp (φdeg w))).comp
        equivDS.symm.toLinearMap
  have hφlin_homog : ∀ (w : ℤ) (y : (blowupLaurent R r).2.2.2.1 w),
      φlin (y : (blowupLaurent R r).1) = ((φdeg w y) : (blowupLaurent R r).1) := by
    intro w y
    have hsymm : equivDS.symm (y : (blowupLaurent R r).1) =
        DirectSum.lof R ℤ (fun w => (blowupLaurent R r).2.2.2.1 w) w y := by
      apply EquivLike.injective equivDS
      rw [LinearEquiv.apply_symm_apply]
      show (y : (blowupLaurent R r).1) =
        (DirectSum.coeLinearMap _) (DirectSum.lof R ℤ _ w y)
      simp
    show ((DirectSum.toModule R ℤ _ (fun w =>
        ((blowupLaurent R r).2.2.2.1 (w + -(2 * (k : ℤ)))).subtype.comp (φdeg w))).comp
          equivDS.symm.toLinearMap) (y : (blowupLaurent R r).1) = _
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm]
    simp [DirectSum.toModule_lof]
  refine ⟨φlin, ?_, ?_⟩
  · intro w s hs
    show φlin s ∈ (blowupLaurent R r).2.2.2.1 (w + -(2 * (k : ℤ)))
    have hmem : ((φdeg w ⟨s, hs⟩) : (blowupLaurent R r).1) ∈
        (blowupLaurent R r).2.2.2.1 (w + -(2 * (k : ℤ))) := (φdeg w ⟨s, hs⟩).2
    rwa [← hφlin_homog w ⟨s, hs⟩] at hmem
  · intro s j t
    obtain ⟨c, hc⟩ := (LaurentCompletionPresentation.isInternal p).2 s
    have hzero_id : ∀ (w : ℤ) (y : (blowupLaurent R r).2.2.2.1 w) (j : ℕ) (t : ℤ),
        w ≠ (j : ℤ) * 2 + t * degA →
          LaurentCompletionPresentation.coefficient p j t (y : (blowupLaurent R r).1) = 0 := by
      intro w y j t hw
      have h := LaurentCompletionPresentation.coefficient_eq_zero p j t w
        ((LaurentCompletionPresentation.degreeEquiv p w).symm y) hw
      rwa [LinearEquiv.apply_symm_apply] at h
    have hzero_φ : ∀ (w : ℤ) (y : (blowupLaurent R r).2.2.2.1 w) (j : ℕ) (t : ℤ),
        w ≠ (j : ℤ) * 2 + t * degA + 2 * (k : ℤ) →
          LaurentCompletionPresentation.coefficient p j t
            ((φdeg w y) : (blowupLaurent R r).1) = 0 := by
      intro w y j t hw
      have hw' : w + -(2 * (k : ℤ)) ≠ (j : ℤ) * 2 + t * degA := by
        intro hdeg
        apply hw
        linear_combination hdeg
      have h := LaurentCompletionPresentation.coefficient_eq_zero p j t
        (w + -(2 * (k : ℤ)))
        ((LaurentCompletionPresentation.degreeEquiv p (w + -(2 * (k : ℤ)))).symm
          (φdeg w y)) hw'
      rwa [LinearEquiv.apply_symm_apply] at h
    have hs_sum : s = ∑ w ∈ c.support, ((c w) : (blowupLaurent R r).1) := by
      conv_lhs => rw [← hc, ← DirectSum.sum_support_of c]
      simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    have hφsum : φlin s = ∑ w ∈ c.support, ((φdeg w (c w)) : (blowupLaurent R r).1) := by
      conv_lhs => rw [hs_sum, map_sum]
      exact Finset.sum_congr rfl fun w _ => hφlin_homog w (c w)
    have pick_id : ∀ (j : ℕ) (t : ℤ), LaurentCompletionPresentation.coefficient p j t s =
        LaurentCompletionPresentation.coefficient p j t
          ((c ((j : ℤ) * 2 + t * degA)) : (blowupLaurent R r).1) := by
      intro j t
      rw [hs_sum, map_sum]
      refine Finset.sum_eq_single ((j : ℤ) * 2 + t * degA)
        (fun w _ hw => hzero_id w (c w) j t hw) ?_
      intro hwnot
      simp [DFinsupp.notMem_support_iff.1 hwnot]
    have pick_φ : ∀ (j : ℕ) (t : ℤ),
        LaurentCompletionPresentation.coefficient p j t (φlin s) =
          LaurentCompletionPresentation.coefficient p j t
            ((φdeg ((j : ℤ) * 2 + t * degA + 2 * (k : ℤ))
              (c ((j : ℤ) * 2 + t * degA + 2 * (k : ℤ)))) : (blowupLaurent R r).1) := by
      intro j t
      rw [hφsum, map_sum]
      refine Finset.sum_eq_single ((j : ℤ) * 2 + t * degA + 2 * (k : ℤ))
        (fun w _ hw => hzero_φ w (c w) j t hw) ?_
      intro hwnot
      simp [DFinsupp.notMem_support_iff.1 hwnot]
    show LaurentCompletionPresentation.coefficient p j t (φlin s) =
      if j = 0 then LaurentCompletionPresentation.coefficient p k t s else 0
    by_cases hj : j = 0
    · subst hj
      have hW : ((0 : ℕ) : ℤ) * 2 + t * degA + 2 * (k : ℤ) = (k : ℤ) * 2 + t * degA := by
        push_cast
        ring
      rw [ite_eq_left rfl, pick_φ, hcoeffφ, ite_eq_left rfl, hW, ← pick_id]
    · rw [ite_eq_right hj, pick_φ, hcoeffφ, ite_eq_right hj]

end HodgeAtoms
