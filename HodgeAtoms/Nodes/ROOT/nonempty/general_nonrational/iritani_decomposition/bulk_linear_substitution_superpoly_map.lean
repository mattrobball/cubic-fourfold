module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- The polynomial-level bulk substitution: on the countable bulk superpolynomial
algebra `B` for `d`, the `ℂ`-algebra endomorphism sending each bulk generator `b_k` to
the linear substitution by `M` on the listed indices (and fixing the others) exists. -/
theorem bulkLinearSubstitutionSuperPolyMap
    {d : {k : ℕ // 0 < k} → ℕ}
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α)) :
    ∃ φ : TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)),
      ∀ k : {k : ℕ // 0 < k},
        φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k := by
  classical
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let evImage : E → MvPolynomial E ℂ := fun e =>
    if h : ∃ β : Fin (L + 1), j β = e.1 then
      ∑ α : Fin (L + 1), if hα : Even (d (j α)) then
        M h.choose α • (MvPolynomial.X ⟨j α, hα⟩ : MvPolynomial E ℂ) else 0
    else MvPolynomial.X e
  let odImage : O → O →₀ ℂ := fun o =>
    if h : ∃ β : Fin (L + 1), j β = o.1 then
      ∑ α : Fin (L + 1), if hα : Odd (d (j α)) then
        M h.choose α • (Finsupp.single ⟨j α, hα⟩ (1 : ℂ) : O →₀ ℂ) else 0
    else Finsupp.single o 1
  let f_even : MvPolynomial E ℂ →ₐ[ℂ] MvPolynomial E ℂ := MvPolynomial.aeval evImage
  let f_oddLin : (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) :=
    Finsupp.lsum ℂ (fun o => LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (odImage o))
  let f_odd : ExteriorAlgebra ℂ (O →₀ ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) :=
    ExteriorAlgebra.map f_oddLin
  have hev : ∀ e : E, evImage e = if h : ∃ β : Fin (L + 1), j β = e.1 then
      ∑ α : Fin (L + 1),
        if hα : Even (d (j α)) then M h.choose α • (MvPolynomial.X ⟨j α, hα⟩ : MvPolynomial E ℂ)
        else 0
    else MvPolynomial.X e := fun e => rfl
  have hod : ∀ o : O, odImage o = if h : ∃ β : Fin (L + 1), j β = o.1 then
      ∑ α : Fin (L + 1),
        if hα : Odd (d (j α)) then M h.choose α • (Finsupp.single ⟨j α, hα⟩ (1 : ℂ) : O →₀ ℂ)
        else 0
    else Finsupp.single o 1 := fun o => rfl
  have hofd : ∀ o : O, f_oddLin (Finsupp.single o (1 : ℂ)) = odImage o := by
    intro o
    rw [show f_oddLin = Finsupp.lsum ℂ (fun o =>
        LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (odImage o)) from rfl,
      Finsupp.lsum_single]
    simp [LinearMap.smulRight_apply]
  have hnat_even : ∀ {k' : {n : ℕ // 0 < n}} (hk' : Even (d k')),
      natBulkGenerator ℂ d k' =
        (MvPolynomial.X ⟨k', hk'⟩ : MvPolynomial E ℂ) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (O →₀ ℂ)) := by
    intro k' hk'
    exact natBulkGenerator_of_even ℂ d k' hk'
  have hnat_odd : ∀ {k' : {n : ℕ // 0 < n}} (hk' : Odd (d k')),
      natBulkGenerator ℂ d k' = (1 : MvPolynomial E ℂ) ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single ⟨k', hk'⟩ (1 : ℂ)) := by
    intro k' hk'
    exact natBulkGenerator_of_odd ℂ d k' hk'
  have hsum_even : ∀ (β₀ : Fin (L + 1)) (k' : {n : ℕ // 0 < n}) (hk' : Even (d k'))
      (hj₀ : j β₀ = k'),
      (∑ α : Fin (L + 1), M β₀ α • natBulkGenerator ℂ d (j α)) =
        ∑ α : Fin (L + 1), if hα : Even (d (j α)) then
          M β₀ α • ((MvPolynomial.X ⟨j α, hα⟩ : MvPolynomial E ℂ) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ (O →₀ ℂ))) else 0 := by
    intro β₀ k' hk' hj₀
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : Even (d (j α))
    · rw [hnat_even hα, dif_pos hα]
    · have hαo : Odd (d (j α)) := Nat.not_even_iff_odd.mp hα
      rw [hnat_odd hαo, dif_neg hα]
      have h0 : M β₀ α = 0 := by
        by_contra hne
        have hdeg := hM β₀ α hne
        rw [hj₀] at hdeg
        have hok : Odd (d k') := hdeg.symm ▸ hαo
        exact (Nat.not_even_iff_odd.mpr hok) hk'
      rw [h0, zero_smul]
  have hsum_odd : ∀ (β₀ : Fin (L + 1)) (k' : {n : ℕ // 0 < n}) (hk' : Odd (d k'))
      (hj₀ : j β₀ = k'),
      (∑ α : Fin (L + 1), M β₀ α • natBulkGenerator ℂ d (j α)) =
        ∑ α : Fin (L + 1), if hα : Odd (d (j α)) then
          M β₀ α • ((1 : MvPolynomial E ℂ) ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single ⟨j α, hα⟩ (1 : ℂ))) else 0 := by
    intro β₀ k' hk' hj₀
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : Odd (d (j α))
    · rw [hnat_odd hα, dif_pos hα]
    · have hαe : Even (d (j α)) := Nat.not_odd_iff_even.mp hα
      rw [hnat_even hαe, dif_neg hα]
      have h0 : M β₀ α = 0 := by
        by_contra hne
        have hdeg := hM β₀ α hne
        rw [hj₀] at hdeg
        have hok : Even (d k') := hdeg.symm ▸ hαe
        exact (Nat.not_odd_iff_even.mpr hok) hk'
      rw [h0, zero_smul]
  refine ⟨Algebra.TensorProduct.map f_even f_odd, fun k => ?_⟩
  by_cases hk : Even (d k)
  · have hev_k : evImage ⟨k, hk⟩ = if h : ∃ β : Fin (L + 1), j β = k then
        ∑ α : Fin (L + 1), if hα : Even (d (j α)) then
          M h.choose α • (MvPolynomial.X ⟨j α, hα⟩ : MvPolynomial E ℂ) else 0
      else MvPolynomial.X ⟨k, hk⟩ := hev ⟨k, hk⟩
    rw [hnat_even hk]
    simp only [Algebra.TensorProduct.map_tmul, map_one, MvPolynomial.aeval_X,
      show f_even = MvPolynomial.aeval evImage from rfl]
    rw [hev_k]
    by_cases h : ∃ β : Fin (L + 1), j β = k
    · have hRHS : bulkLinearSubstitution (natBulkGenerator ℂ d) j M k =
          ∑ α : Fin (L + 1), M h.choose α • natBulkGenerator ℂ d (j α) := by
        have h1 := bulkLinearSubstitution_apply_of_mem (natBulkGenerator ℂ d) j M hj h.choose
        rw [h.choose_spec] at h1
        exact h1
      rw [dif_pos h, hRHS, hsum_even h.choose k hk h.choose_spec,
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hα : Even (d (j α))
      · rw [dif_pos hα, dif_pos hα, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      · rw [dif_neg hα, dif_neg hα]
        simp
    · rw [dif_neg h,
        bulkLinearSubstitution_apply_of_not_mem (natBulkGenerator ℂ d) j M k h, hnat_even hk]
  · have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
    have hod_k : odImage ⟨k, hko⟩ = if h : ∃ β : Fin (L + 1), j β = k then
        ∑ α : Fin (L + 1), if hα : Odd (d (j α)) then
          M h.choose α • (Finsupp.single ⟨j α, hα⟩ (1 : ℂ) : O →₀ ℂ) else 0
      else Finsupp.single ⟨k, hko⟩ (1 : ℂ) := hod ⟨k, hko⟩
    rw [hnat_odd hko]
    simp only [Algebra.TensorProduct.map_tmul, map_one,
      show f_odd = ExteriorAlgebra.map f_oddLin from rfl, ExteriorAlgebra.map_apply_ι]
    rw [hofd, hod_k]
    by_cases h : ∃ β : Fin (L + 1), j β = k
    · have hRHS : bulkLinearSubstitution (natBulkGenerator ℂ d) j M k =
          ∑ α : Fin (L + 1), M h.choose α • natBulkGenerator ℂ d (j α) := by
        have h1 := bulkLinearSubstitution_apply_of_mem (natBulkGenerator ℂ d) j M hj h.choose
        rw [h.choose_spec] at h1
        exact h1
      rw [dif_pos h, hRHS, hsum_odd h.choose k hko h.choose_spec,
        map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hα : Odd (d (j α))
      · rw [dif_pos hα, dif_pos hα, map_smul, TensorProduct.tmul_smul]
      · rw [dif_neg hα, dif_neg hα, map_zero, TensorProduct.tmul_zero]
    · rw [dif_neg h,
        bulkLinearSubstitution_apply_of_not_mem (natBulkGenerator ℂ d) j M k h, hnat_odd hko]

end HodgeAtoms
