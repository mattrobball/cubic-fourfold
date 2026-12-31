module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_constant_projection.scalar_eval_phiGL

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Setting `z = 0` on the graded Laurent scalar algebra `R[z]((a))`: a degree-preserving
`R`-algebra endomorphism whose `z^j a^t` coefficient is the `a^t` coefficient of its input when
`j = 0` and zero otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_constant_projection.scalar_eval"]
theorem blowupLaurent_zeroEval_exists (R : Type) [CommRing R] (r : ℤ) :
    ∃ φ : (blowupLaurent R r).1 →ₐ[R] (blowupLaurent R r).1,
      (∀ (w : ℤ) (s : (blowupLaurent R r).1), s ∈ (blowupLaurent R r).2.2.2.1 w →
        φ s ∈ (blowupLaurent R r).2.2.2.1 w) ∧
      ∀ (s : (blowupLaurent R r).1) (j : ℕ) (t : ℤ),
        (blowupLaurent R r).2.2.2.2.1.2.2 j t (φ s) =
          if j = 0 then (blowupLaurent R r).2.2.2.2.1.2.2 0 t s else 0 := by
  classical
  let degA : ℤ := if Even r then -2 else -1
  -- The evaluation-at-zero map on homogeneous Laurent pieces, preserving the filtration.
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
  let Ψ : LaurentPolynomial (Polynomial R) →ₐ[R] LaurentPolynomial (Polynomial R) :=
    AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.aeval (0 : Polynomial R))
  have hΨcoeff : ∀ (f : LaurentPolynomial (Polynomial R)) (k : ℤ),
      (Ψ f).coeff k = (Polynomial.aeval (0 : Polynomial R)) (f.coeff k) := by
    intro f k
    show ((AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.aeval (0 : Polynomial R))) f).coeff k = _
    exact AddMonoidAlgebra.coeff_mapAlgHom _ f k
  have haeval0 : ∀ (q : Polynomial R) (j : ℕ),
      ((Polynomial.aeval (0 : Polynomial R)) q).coeff j =
        if j = 0 then q.coeff 0 else 0 := by
    intro q j
    have h : (Polynomial.aeval (0 : Polynomial R)) q = Polynomial.C (q.coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero']
      simp
    rw [h]
    simp [Polynomial.coeff_C]
  have hΨmem : ∀ (w : ℤ) (f : GLw w), Ψ (f : LaurentPolynomial (Polynomial R)) ∈ GLw w := by
    intro w f
    rw [hGLmem]
    intro k j hne
    rw [hΨcoeff, haeval0] at hne
    split_ifs at hne with hj
    · subst hj
      have hfdeg := (hGLmem w (f : LaurentPolynomial (Polynomial R))).mp f.2 k 0 hne
      simpa using hfdeg
    · exact absurd rfl hne
  let ψGL : ∀ w : ℤ, GLw w →ₗ[R] GLw w := fun w =>
    LinearMap.codRestrict (GLw w) (Ψ.toLinearMap.comp (GLw w).subtype) (hΨmem w)
  have hψGLcoe : ∀ (w : ℤ) (f : GLw w),
      ((ψGL w f) : LaurentPolynomial (Polynomial R)) =
        Ψ (f : LaurentPolynomial (Polynomial R)) := fun w f => rfl
  have hfilt : ∀ (w : ℤ) (n : ℕ), KL w n ≤ Submodule.comap (ψGL w) (KL w n) := by
    intro w n f hf
    have hfIL : ∀ k : ℤ, k < (n : ℤ) →
        ((f : GLw w) : LaurentPolynomial (Polynomial R)).coeff k = 0 :=
      (hILmem n _).mp hf
    show Ψ (f : LaurentPolynomial (Polynomial R)) ∈ IL n
    rw [hILmem]
    intro k hk
    rw [hΨcoeff, hfIL k hk, map_zero]
  let p := (blowupLaurent R r).2.2.2.2
  have hdegA' : degA = -1 ∨ degA = -2 := by
    show (if Even r then -2 else -1) = -1 ∨ (if Even r then -2 else -1) = -2
    split_ifs <;> simp
  obtain ⟨φdeg, hseq, hmuldeg⟩ :=
    scalarEval_phiGL_exists R degA p hdegA' ψGL hfilt hψGLcoe
  obtain ⟨hcoeffφ, hφone_deg, hφscalar_deg⟩ :=
    scalarEval_phiGL_properties R degA p ψGL φdeg hψGLcoe hseq
  -- Assemble the homogeneous maps over the internal direct sum.
  let equivDS : (⨁ w : ℤ, (blowupLaurent R r).2.2.2.1 w) ≃ₗ[R] (blowupLaurent R r).1 :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (LaurentCompletionPresentation.isInternal p)
  have hequiv_of : ∀ (w : ℤ) (y : (blowupLaurent R r).2.2.2.1 w),
      equivDS (DirectSum.of (fun w => (blowupLaurent R r).2.2.2.1 w) w y) =
        (y : (blowupLaurent R r).1) := by
    intro w y
    show DirectSum.coeLinearMap _ (DirectSum.of _ w y) = (y : (blowupLaurent R r).1)
    simp
  let φlin : (blowupLaurent R r).1 →ₗ[R] (blowupLaurent R r).1 :=
    (DirectSum.toModule R ℤ _ (fun w =>
      ((blowupLaurent R r).2.2.2.1 w).subtype.comp (φdeg w))).comp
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
        ((blowupLaurent R r).2.2.2.1 w).subtype.comp (φdeg w))).comp
          equivDS.symm.toLinearMap) (y : (blowupLaurent R r).1) = _
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm]
    simp [DirectSum.toModule_lof]
  refine ⟨{ toFun := φlin,
            map_one' := ?_,
            map_mul' := ?_,
            map_zero' := map_zero φlin,
            map_add' := fun x y => map_add φlin x y,
            commutes' := ?_ }, ?_, ?_⟩
  · -- `φ 1 = 1`
    have h := hφlin_homog 0 ⟨1, LaurentCompletionPresentation.one_mem p⟩
    rw [hφone_deg] at h
    exact h
  · -- `φ (x * y) = φ x * φ y`, by direct-sum induction from the homogeneous case
    intro x y
    obtain ⟨c, rfl⟩ := equivDS.surjective x
    obtain ⟨d, rfl⟩ := equivDS.surjective y
    induction c using DirectSum.induction_on with
    | zero => simp
    | of w x =>
      induction d using DirectSum.induction_on with
      | zero => simp
      | of v y =>
        rw [hequiv_of w x, hequiv_of v y]
        show φlin ((⟨(x : (blowupLaurent R r).1) * (y : (blowupLaurent R r).1),
            LaurentCompletionPresentation.mul_mem p w v x y⟩ :
              (blowupLaurent R r).2.2.2.1 (w + v)) : (blowupLaurent R r).1) =
          φlin (x : (blowupLaurent R r).1) * φlin (y : (blowupLaurent R r).1)
        rw [hφlin_homog, hφlin_homog, hφlin_homog, hmuldeg]
      | add d1 d2 ih1 ih2 =>
        simp only [map_add, mul_add, ih1, ih2]
    | add c1 c2 ih1 ih2 =>
      simp only [map_add, add_mul, ih1, ih2]
  · -- `φ` fixes scalars
    intro r0
    have h := hφlin_homog 0 ⟨algebraMap R (blowupLaurent R r).1 r0, LaurentCompletionPresentation.algebraMap_mem p r0⟩
    rw [hφscalar_deg r0] at h
    exact h
  · -- homogeneity
    intro w s hs
    show φlin s ∈ (blowupLaurent R r).2.2.2.1 w
    have hmem : ((φdeg w ⟨s, hs⟩) : (blowupLaurent R r).1) ∈ (blowupLaurent R r).2.2.2.1 w :=
      (φdeg w ⟨s, hs⟩).2
    rwa [← hφlin_homog w ⟨s, hs⟩] at hmem
  · -- coefficients
    intro s j t
    obtain ⟨c, hc⟩ := (LaurentCompletionPresentation.isInternal p).2 s
    have hzero : ∀ (w : ℤ) (y : (blowupLaurent R r).2.2.2.1 w) (j : ℕ) (t : ℤ),
        w ≠ (j : ℤ) * 2 + t * degA → LaurentCompletionPresentation.coefficient p j t (y : (blowupLaurent R r).1) = 0 := by
      intro w y j t hw
      have h := LaurentCompletionPresentation.coefficient_eq_zero p j t w ((LaurentCompletionPresentation.degreeEquiv p w).symm y) hw
      rwa [LinearEquiv.apply_symm_apply] at h
    have hs_sum : s = ∑ w ∈ c.support, ((c w) : (blowupLaurent R r).1) := by
      conv_lhs => rw [← hc, ← DirectSum.sum_support_of c]
      simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    have hφsum : φlin s = ∑ w ∈ c.support, ((φdeg w (c w)) : (blowupLaurent R r).1) := by
      conv_lhs => rw [hs_sum, map_sum]
      exact Finset.sum_congr rfl fun w _ => hφlin_homog w (c w)
    have pick_id : ∀ (j : ℕ) (t : ℤ), LaurentCompletionPresentation.coefficient p j t s =
        LaurentCompletionPresentation.coefficient p j t ((c ((j : ℤ) * 2 + t * degA)) : (blowupLaurent R r).1) := by
      intro j t
      rw [hs_sum, map_sum]
      refine Finset.sum_eq_single ((j : ℤ) * 2 + t * degA) (fun w _ hw => hzero w (c w) j t hw) ?_
      intro hwnot
      simp [DFinsupp.notMem_support_iff.1 hwnot]
    have pick_φ : ∀ (j : ℕ) (t : ℤ), LaurentCompletionPresentation.coefficient p j t (φlin s) =
        LaurentCompletionPresentation.coefficient p j t ((φdeg ((j : ℤ) * 2 + t * degA)
          (c ((j : ℤ) * 2 + t * degA))) : (blowupLaurent R r).1) := by
      intro j t
      rw [hφsum, map_sum]
      refine Finset.sum_eq_single ((j : ℤ) * 2 + t * degA)
        (fun w _ hw => hzero w (φdeg w (c w)) j t hw) ?_
      intro hwnot
      simp [DFinsupp.notMem_support_iff.1 hwnot]
    show LaurentCompletionPresentation.coefficient p j t (φlin s) = if j = 0 then LaurentCompletionPresentation.coefficient p 0 t s else 0
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left rfl, pick_φ, hcoeffφ, ite_eq_left rfl, ← pick_id]
    · rw [ite_eq_right hj, pick_φ, hcoeffφ, ite_eq_right hj]

end HodgeAtoms
