module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.completion_isomorphism.compatible_limit_recovery
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.completion_isomorphism.truncation_product_compatibility
public import Mathlib.Basic.Complex.Basic
public section
open scoped TensorProduct
universe u_R u_J

/-- For every degree and coefficient family, its finite truncation is represented in the corresponding homogeneous ambient subspace; truncation classes are compatible across levels and additive in the coefficient family; every compatible family of quotient classes with homogeneous representatives comes from a unique coefficient family; products of representatives agree with signed coefficient convolution in each quotient; and the class of each homogeneous scalar `r ⊗ 1` is the truncation of the zero-exponent coefficient family `unit n r`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.completion_isomorphism.child2"]
theorem HodgeAtoms.gradedCompletionIdentification_completionIsomorphism_components
    {R : Type u_R} [CommRing R] [Algebra ℂ R]
    (𝒜 : ℤ → Submodule ℂ R) [GradedAlgebra 𝒜]
    {J : Type u_J} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let unit : ∀ n : ℤ, 𝒜 n →
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1) :=
      fun n r I => if h : I.1 = 0 then ⟨r.1, by rw [h, map_zero, sub_zero]; exact r.2⟩ else 0
    let e : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} →
        MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ) :=
      fun I => MvPolynomial.monomial (I.1.subtypeDomain fun j => ε j = 0) (1 : ℂ) ⊗ₜ
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})).ExteriorAlgebra
          (Finset.univ.filter fun j : {j : J // ε j = 1} => I.1 j.1 = 1)
    let Aw : ℤ → Submodule ℂ (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := fun w =>
      Submodule.span ℂ {x | ∃ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
        ∃ r ∈ 𝒜 (w - Finsupp.weight d I.1), x = r ⊗ₜ e I}
    let FN : ℕ → Submodule ℂ (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := fun N =>
      Submodule.span ℂ {x | ∃ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
        N ≤ I.1.degree ∧ ∃ r : R, x = r ⊗ₜ e I}
    let Φ : ∀ w : ℤ, (∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) → ∀ N : ℕ, (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N :=
      fun _w a N => Submodule.Quotient.mk (∑ I ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm
          fun _ : J => N)).filter (fun I => I.degree < N),
          if h : ∀ j, ε j = 1 → I j ≤ 1 then ((a ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩) else 0)
    (∀ (w : ℤ) (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) (N : ℕ),
        ∃ y ∈ Aw w, (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = Φ w a N) ∧
    (∀ (w : ℤ) (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) (N M : ℕ), N ≤ M → ∀ y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))),
        (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN M) = Φ w a M → (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = Φ w a N) ∧
    (∀ (w : ℤ) (a b : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)), Φ w (a + b) = Φ w a + Φ w b) ∧
    (∀ (w : ℤ) (x : ∀ N : ℕ, (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N),
        (∀ N : ℕ, ∃ y ∈ Aw w, (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = x N) →
        (∀ (N M : ℕ), N ≤ M → ∀ y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))),
          (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN M) = x M → (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = x N) →
        ∃! a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1), Φ w a = x) ∧
    (∀ (w v : ℤ) (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) (b : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (v - Finsupp.weight d I.1)) (N : ℕ) (x y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ)))),
        x ∈ Aw w → y ∈ Aw v →
        (Submodule.Quotient.mk x : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = Φ w a N → (Submodule.Quotient.mk y : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = Φ v b N →
        (Submodule.Quotient.mk (x * y) : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = Φ (w + v) (F.2.2.2.2.2 w v a b) N) ∧
    (∀ (n : ℤ) (r : 𝒜 n) (N : ℕ),
        (Submodule.Quotient.mk ((r : R) ⊗ₜ (1 : MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) : (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N) = Φ n (unit n r) N):= by
  classical
  intro F unit e Aw FN Φ
  let Index := {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}
  let Coeff := fun w : ℤ => ∀ I : Index, 𝒜 (w - Finsupp.weight d I.1)
  let Ambient := R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
    ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))
  let truncSet := fun N : ℕ =>
    (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : J => N)).filter
      (fun I : J →₀ ℕ => I.degree < N)
  let truncTerm (w : ℤ) (a : Coeff w) (I : J →₀ ℕ) : Ambient :=
    if h : ∀ j, ε j = 1 → I j ≤ 1 then
      ((a ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩) else 0
  let truncSum (w : ℤ) (a : Coeff w) (N : ℕ) : Ambient :=
    ∑ I ∈ truncSet N, truncTerm w a I
  have hΦ (w : ℤ) (a : Coeff w) (N : ℕ) :
      Φ w a N = Submodule.Quotient.mk (truncSum w a N) := rfl
  have h1 : ∀ (w : ℤ) (a : Coeff w) (N : ℕ),
      ∃ y : Ambient, y ∈ Aw w ∧ Submodule.Quotient.mk y = Φ w a N := by
    intro w a N
    refine ⟨truncSum w a N, ?_, ?_⟩
    · change truncSum w a N ∈ Submodule.span ℂ _
      dsimp only [truncSum]
      apply Submodule.sum_mem _
      intro I hI
      by_cases h : ∀ j, ε j = 1 → I j ≤ 1
      · simp only [truncTerm, dite_eq_left h]
        apply Submodule.subset_span
        exact ⟨⟨I, h⟩, (a ⟨I, h⟩ : R), (a ⟨I, h⟩).property, rfl⟩
      · simp only [truncTerm, dite_eq_right h]
        exact Submodule.zero_mem _
    · rw [hΦ]
  have h2 : ∀ (w : ℤ) (a : Coeff w) (N M : ℕ), N ≤ M →
      ∀ y : Ambient, Submodule.Quotient.mk y = Φ w a M →
        Submodule.Quotient.mk y = Φ w a N := by
    intro w a N M hNM y hy
    have hs : truncSet N ⊆ truncSet M := by
      intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIic, hdeg⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Iic.mpr ?_, lt_of_lt_of_le hdeg hNM⟩
      have hIle := Finset.mem_Iic.mp hIic
      rw [Finsupp.le_iff] at hIle ⊢
      intro j hj
      have hjN := hIle j hj
      change I j ≤ N at hjN
      change I j ≤ M
      exact hjN.trans hNM
    have hdiff : truncSum w a M - truncSum w a N =
        ∑ I ∈ truncSet M \ truncSet N, truncTerm w a I := by
      dsimp only [truncSum]
      rw [← Finset.sum_sdiff hs]
      exact add_sub_cancel_right _ _
    have htail : ∑ I ∈ truncSet M \ truncSet N, truncTerm w a I ∈ FN N := by
      apply Submodule.sum_mem _
      intro I hI
      rcases Finset.mem_sdiff.mp hI with ⟨hIM, hIN⟩
      rcases Finset.mem_filter.mp hIM with ⟨hIic, hdegM⟩
      have hnotlt : ¬ I.degree < N := by
        intro hdegN
        have hIleN : I ≤ Finsupp.equivFunOnFinite.symm (fun _ : J => N) := by
          rw [Finsupp.le_iff]
          intro j hj
          have hjdeg := Finsupp.le_degree j I
          change I j ≤ N
          omega
        have hInN : I ∈ truncSet N :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hIleN, hdegN⟩
        exact hIN hInN
      have hNdeg : N ≤ I.degree := Nat.le_of_not_lt hnotlt
      by_cases h : ∀ j, ε j = 1 → I j ≤ 1
      · simp only [truncTerm, dite_eq_left h]
        apply Submodule.subset_span
        exact ⟨⟨I, h⟩, hNdeg, (a ⟨I, h⟩ : R), rfl⟩
      · simp only [truncTerm, dite_eq_right h]
        exact Submodule.zero_mem _
    have hFNMN : FN M ≤ FN N := by
      change Submodule.span ℂ _ ≤ Submodule.span ℂ _
      apply Submodule.span_mono
      rintro z ⟨I, hMdeg, r, rfl⟩
      exact ⟨I, le_trans hNM hMdeg, r, rfl⟩
    have hEqM : (Submodule.Quotient.mk (p := FN M) y : Ambient ⧸ FN M) =
        Submodule.Quotient.mk (p := FN M) (truncSum w a M) := by
      simpa only [hΦ] using hy
    have hRelM : y - truncSum w a M ∈ FN M :=
      (Submodule.Quotient.eq (FN M)).1 hEqM
    have hRelN : y - truncSum w a M ∈ FN N := hFNMN hRelM
    have hRelTail : truncSum w a M - truncSum w a N ∈ FN N := by
      rw [hdiff]
      exact htail
    have hRel : y - truncSum w a N ∈ FN N := by
      have hdecomp : y - truncSum w a N =
          (y - truncSum w a M) + (truncSum w a M - truncSum w a N) := by abel
      rw [hdecomp]
      exact (FN N).add_mem hRelN hRelTail
    rw [hΦ]
    exact (Submodule.Quotient.eq (FN N)).2 hRel
  have h3 : ∀ (w : ℤ) (a b : Coeff w), Φ w (a + b) = Φ w a + Φ w b := by
    intro w a b
    funext N
    change Φ w (a + b) N = Φ w a N + Φ w b N
    rw [hΦ, hΦ, hΦ]
    rw [← Submodule.Quotient.mk_add (FN N)]
    congr 1
    dsimp only [truncSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    by_cases h : ∀ j, ε j = 1 → I j ≤ 1
    · simp only [truncTerm, dite_eq_left h]
      change (((a ⟨I, h⟩ : R) + (b ⟨I, h⟩ : R)) ⊗ₜ e ⟨I, h⟩) =
        (a ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩ + (b ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩
      rw [TensorProduct.add_tmul]
    · simp only [truncTerm, dite_eq_right h, zero_add]
  have h4 : ∀ (w : ℤ) (x : ∀ N : ℕ, Ambient ⧸ FN N),
      (∀ N : ℕ, ∃ y : Ambient, y ∈ Aw w ∧ Submodule.Quotient.mk y = x N) →
      (∀ (N M : ℕ), N ≤ M → ∀ y : Ambient,
        Submodule.Quotient.mk y = x M → Submodule.Quotient.mk y = x N) →
      ∃! a : Coeff w, Φ w a = x := by
    exact HodgeAtoms.gradedCompletionIdentification_compatibleLimitRecovery (𝒜 := 𝒜) d ε
  have h5 : ∀ (w v : ℤ) (a : Coeff w) (b : Coeff v) (N : ℕ)
      (x y : Ambient), x ∈ Aw w → y ∈ Aw v →
      Submodule.Quotient.mk x = Φ w a N → Submodule.Quotient.mk y = Φ v b N →
      Submodule.Quotient.mk (x * y) = Φ (w + v) (F.2.2.2.2.2 w v a b) N := by
    exact HodgeAtoms.gradedCompletionIdentification_truncationProductCompatibility (𝒜 := 𝒜) d ε oddPieceZero degreeParity
  have hzadm : ∀ j, ε j = 1 → (0 : J →₀ ℕ) j ≤ 1 := by
    intro j hj
    simp
  have hpoly0 : MvPolynomial.monomial (0 : {j : J // ε j = 0} →₀ ℕ) (1 : ℂ) = 1 := by
    ext m
    simp
  have hext0 : (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})).ExteriorAlgebra
      (∅ : Finset {j : J // ε j = 1}) = 1 := by
    rw [ExteriorAlgebra.basis_apply]
    simp only [Finset.card_empty, ExteriorAlgebra.ιMulti_family]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  have he0 : e ⟨0, hzadm⟩ = 1 := by
    simp [e, hpoly0, hext0, Algebra.TensorProduct.one_def]
  have h6 : ∀ (n : ℤ) (r : 𝒜 n) (N : ℕ),
      Submodule.Quotient.mk ((r : R) ⊗ₜ (1 : MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) = Φ n (unit n r) N := by
    intro n r N
    by_cases hN : N = 0
    · subst N
      rw [hΦ]
      have hzero : truncSum n (unit n r) 0 = 0 := by
        simp [truncSum, truncSet]
      rw [hzero]
      apply (Submodule.Quotient.mk_eq_zero (FN 0)).2
      change (r : R) ⊗ₜ (1 : MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ)) ∈ Submodule.span ℂ _
      apply Submodule.subset_span
      refine ⟨⟨0, ?_⟩, Nat.zero_le _, (r : R), ?_⟩
      · intro j hj
        simp
      · rw [he0]
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      have hzero : (0 : J →₀ ℕ) ∈ truncSet N := by
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_Iic.mpr
          rw [Finsupp.le_iff]
          intro j hj
          simp
        · simp [hNpos]
      have hsum : truncSum n (unit n r) N =
          (r : R) ⊗ₜ (1 : MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ)) := by
        dsimp only [truncSum]
        rw [Finset.sum_eq_single (0 : J →₀ ℕ)]
        · simp [truncTerm, unit, e, hpoly0, hext0]
          rw [← Algebra.TensorProduct.one_def]
        · intro I hI hI0
          simp [truncTerm, unit, hI0]
        · intro hnot
          exact (hnot hzero).elim
      rw [hΦ, hsum]
  exact ⟨h1, h2, h3, h4, h5, h6⟩
