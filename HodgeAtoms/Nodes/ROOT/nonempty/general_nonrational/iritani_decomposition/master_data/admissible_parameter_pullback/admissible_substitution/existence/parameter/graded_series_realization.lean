module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.actual_structure_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion

public noncomputable section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A stride-rescaled homogeneous coefficient array in the Laurent parameter defines an element
of the completed algebra with its bulk series and with the expected bidegree. -/
theorem exists_hasBulkSeries_of_homogeneous
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      du ≠ 0 →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β : M | wt β < B}.Finite) →
      {K : Type} → [Fintype K] → (τIndex : K ↪ {a : ℕ // 0 < a}) →
      (δ : K → ℕ) → (∀ i, d (τIndex i) = δ i) → (stride : ℤ) →
      {I : Type} → (u : I → M → (K →₀ ℕ) → ℤ → ℂ) → (q : I → ℕ) →
      (hu : ∀ i β n k, (∀ j, Odd (δ j) → n j ≤ 1) → u i β n k ≠ 0 →
        degM β + du * (stride * k) +
            n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (q i : ℤ) ∧
          n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q i : ZMod 2)) →
      ∃ t : I → A,
        (∀ i, HasBulkSeries laur data τIndex stride (u i) (e (t i))) ∧
        (∀ i, t i ∈ grading (2 - (q i : ℤ), (q i : ZMod 2))) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 F hG hdu hpos hfinite K _ τIndex δ hδ stride I u q hu
  classical
  let G' : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data) :=
    fun wp => Submodule.comap e.symm.toLinearMap (grading wp)
  let P' : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data) :=
    fun p => Submodule.comap e.symm.toLinearMap (𝒜 p)
  let F' : ℕ → Ideal (coneBulkCompletedAlgebra data) :=
    fun m => Ideal.comap e.symm.toRingHom (F m)
  have hG' : IsActualConeBulkStructure data
      (AlgEquiv.refl : coneBulkCompletedAlgebra data ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      G' P' F' :=
    isActualConeBulkStructure_of_equiv data e grading 𝒜 F hG
  let f : I → M → (K →₀ ℕ) → ℤ → ℂ := fun i β n k =>
    if stride ∣ k then u i β n (k / stride) else 0
  have hf_deg : ∀ i β n k, (∀ j, Odd (δ j) → n j ≤ 1) → f i β n k ≠ 0 →
      degM β + du * k + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (q i : ℤ) ∧
        n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q i : ZMod 2) := by
    intro i β n k hn hne
    have hd : stride ∣ k := by
      by_contra hd
      exact hne (by simp [f, hd])
    have hne' : u i β n (k / stride) ≠ 0 := by simpa [f, hd] using hne
    have h := hu i β n (k / stride) hn hne'
    have hmul : stride * (k / stride) = k := Int.mul_ediv_cancel' hd
    refine ⟨?_, h.2⟩
    rw [hmul] at h
    exact h.1
  let coeff : I → M → (K →₀ ℕ) → laur.carrier := fun i β n =>
    if h : ∃ k : ℤ, (∀ j, Odd (δ j) → n j ≤ 1) ∧ f i β n k ≠ 0 then
      laur.presentation.polynomialMap
        (AddMonoidAlgebra.single h.choose (Polynomial.C (f i β n h.choose)))
    else 0
  have hhom : ∀ i β n, (∀ j, Odd (δ j) → n j ≤ 1) → coeff i β n ≠ 0 →
      coeff i β n ∈ laur.grading
          (2 - (q i : ℤ) - degM β -
            n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ)))) ∧
        n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q i : ZMod 2) := by
    intro i β n hn hne
    have hex : ∃ k : ℤ, (∀ j, Odd (δ j) → n j ≤ 1) ∧ f i β n k ≠ 0 := by
      by_contra h
      have hc0 : coeff i β n = 0 := by
        dsimp only [coeff]
        rw [dif_neg h]
      exact hne hc0
    have hcoeff_eq : coeff i β n = laur.presentation.polynomialMap
        (AddMonoidAlgebra.single hex.choose (Polynomial.C (f i β n hex.choose))) := by
      dsimp only [coeff]
      rw [dif_pos hex]
    obtain ⟨hmem, -⟩ := laurentMono_spec laur.presentation hex.choose (f i β n hex.choose)
    have hdeg := (hf_deg i β n hex.choose hn hex.choose_spec.2).1
    have hmul : hex.choose * du =
        2 - (q i : ℤ) - degM β -
          n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) := by
      have hcomm : hex.choose * du = du * hex.choose := mul_comm _ _
      linarith
    refine ⟨?_, (hf_deg i β n hex.choose hn hex.choose_spec.2).2⟩
    rw [hcoeff_eq]
    rw [hmul] at hmem
    exact hmem
  have hx : ∀ i, ∃ x : coneBulkCompletedAlgebra data,
      x ∈ finiteConeBulkCompletion data (Finset.univ.map τIndex) ∧
      x ∈ G' (2 - (q i : ℤ), (q i : ZMod 2)) ∧
      coneBulkCoefficient data 0 (0, ∅) x = coeff i 0 0 ∧
      ∀ β n, (∀ j, Odd (δ j) → n j ≤ 1) →
        coneBulkCoefficient data β
          ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (d j)),
            (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (d j))) x =
          coeff i β n := by
    intro i
    exact coneBulkSeries_exists hfinite data hG' τIndex hδ (2 - (q i : ℤ)) (q i : ZMod 2)
      (coeff i) (hhom i)
  choose x hxfin hxG hx0 hxcoeff using hx
  have hcoeff_read : ∀ i β n m k, (∀ j, Odd (δ j) → n j ≤ 1) →
      laur.presentation.coefficient m k (coeff i β n) =
        if m = 0 ∧ stride ∣ k then u i β n (k / stride) else 0 := by
    intro i β n m k hn
    by_cases hex : ∃ k' : ℤ, (∀ j, Odd (δ j) → n j ≤ 1) ∧ f i β n k' ≠ 0
    · let k0 := hex.choose
      have hk0 : (∀ j, Odd (δ j) → n j ≤ 1) ∧ f i β n k0 ≠ 0 := hex.choose_spec
      have hcoeff_eq : coeff i β n = laur.presentation.polynomialMap
          (AddMonoidAlgebra.single k0 (Polynomial.C (f i β n k0))) := by
        dsimp only [coeff]
        have hk0ex : ∃ k : ℤ, (∀ j, Odd (δ j) → n j ≤ 1) ∧ f i β n k ≠ 0 :=
          ⟨k0, hk0⟩
        rw [dif_pos hk0ex]
      have hread := (laurentMono_spec laur.presentation k0 (f i β n k0)).2 m k
      rw [hcoeff_eq, hread]
      by_cases hcond : m = 0 ∧ stride ∣ k
      · rw [if_pos hcond]
        by_cases hkk : k = k0
        · rw [hkk]
          rw [if_pos ⟨hcond.1, rfl⟩]
          have hd0 : stride ∣ k0 := by
            by_contra hd
            exact hk0.2 (by simp [f, hd])
          simp [f, hd0]
        · have hu_zero : u i β n (k / stride) = 0 := by
            by_contra hune
            have hfk : f i β n k ≠ 0 := by simp [f, hcond.2, hune]
            have h1 := (hf_deg i β n k hn hfk).1
            have h2 := (hf_deg i β n k0 hk0.1 hk0.2).1
            have hkeq : du * k = du * k0 := by linarith
            exact hkk (mul_left_cancel₀ hdu hkeq)
          rw [hu_zero]
          rw [if_neg (fun h => hkk h.2)]
      · rw [if_neg hcond]
        by_cases hbad : m = 0 ∧ k = k0
        · rw [if_pos hbad]
          exfalso
          apply hcond
          refine ⟨hbad.1, ?_⟩
          rw [hbad.2]
          by_contra hd
          exact hk0.2 (by simp [f, hd])
        · rw [if_neg hbad]
    · have hc0 : coeff i β n = 0 := by
        dsimp only [coeff]
        rw [dif_neg hex]
      rw [hc0]
      by_cases hcond : m = 0 ∧ stride ∣ k
      · rw [if_pos hcond]
        have hu_zero : u i β n (k / stride) = 0 := by
          by_contra hune
          exact hex ⟨k, hn, by simp [f, hcond.2, hune]⟩
        rw [hu_zero]
        simp
      · rw [if_neg hcond]
        simp
  refine ⟨fun i => e.symm (x i), ?_, ?_⟩
  · intro i
    rw [show e (e.symm (x i)) = x i from e.apply_symm_apply (x i)]
    rw [hasBulkSeries_iff laur data τIndex stride (u i)]
    refine ⟨hxfin i, ?_⟩
    intro β n m k hn
    have hn' : ∀ j, Odd (δ j) → n j ≤ 1 := fun j hj => hn j (by rw [hδ j]; exact hj)
    rw [hxcoeff i β n hn', hcoeff_read i β n m k hn']
  · intro i
    exact hxG i

end HodgeAtoms
