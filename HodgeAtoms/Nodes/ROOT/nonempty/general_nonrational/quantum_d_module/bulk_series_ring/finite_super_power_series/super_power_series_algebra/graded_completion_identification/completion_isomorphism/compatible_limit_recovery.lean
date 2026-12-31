module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Interval
public section
open scoped TensorProduct
universe u_R u_J

/--
For each integer `w`, compatible classes in all quotients `Ambient ⧸ FN N`, whose
classes at every level have representatives in `Aw w`, come from exactly one
coefficient family `Coeff w`.

The index type consists of finitely supported exponents whose odd coordinates
are at most one. `Coeff w` is the full product of the native graded pieces
`𝒜 (w - Finsupp.weight d I.1)`. The monomial `e I` uses the polynomial
monomial on the even coordinates and the increasing exterior monomial on the
odd support. `Aw w` is the span of these monomials with coefficients in the
corresponding graded piece; `FN N` is the span of all such monomials of total
degree at least `N`.

For a coefficient family `a`, `Φ w a N` is the quotient class of the finite
sum over exponents of degree less than `N`. The theorem states existence and
uniqueness for every `w` and every sequence `x`: each `x N` has an `Aw w`
representative, and for all `N ≤ M` every representative of `x M` has the
same class as `x N` modulo `FN N`. No parity-vanishing or degree-parity
hypothesis is needed for this linear recovery statement.
-/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.completion_isomorphism.compatible_limit_recovery"]
theorem HodgeAtoms.gradedCompletionIdentification_compatibleLimitRecovery
    {R : Type u_R} [CommRing R] [Algebra ℂ R]
    (𝒜 : ℤ → Submodule ℂ R) [GradedAlgebra 𝒜]
    {J : Type u_J} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2) :
    let Index := {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}
    let Coeff := fun w : ℤ => ∀ I : Index, 𝒜 (w - Finsupp.weight d I.1)
    let Ambient := R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))
    let e : Index → MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ) :=
      fun I => MvPolynomial.monomial (I.1.subtypeDomain fun j => ε j = 0) (1 : ℂ) ⊗ₜ
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})).ExteriorAlgebra
          (Finset.univ.filter fun j : {j : J // ε j = 1} => I.1 j.1 = 1)
    let Aw : ℤ → Submodule ℂ Ambient := fun w =>
      Submodule.span ℂ {x | ∃ I : Index, ∃ r ∈ 𝒜 (w - Finsupp.weight d I.1), x = r ⊗ₜ e I}
    let FN : ℕ → Submodule ℂ Ambient := fun N =>
      Submodule.span ℂ {x | ∃ I : Index, N ≤ I.1.degree ∧ ∃ r : R, x = r ⊗ₜ e I}
    let Φ : ∀ w : ℤ, Coeff w → ∀ N : ℕ, Ambient ⧸ FN N :=
      fun _w a N => Submodule.Quotient.mk (∑ I ∈ (Finset.Iic
        (Finsupp.equivFunOnFinite.symm fun _ : J => N)).filter (fun I => I.degree < N),
        if h : ∀ j, ε j = 1 → I j ≤ 1 then
          ((a ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩) else 0)
    ∀ (w : ℤ) (x : ∀ N : ℕ, Ambient ⧸ FN N),
      (∀ N : ℕ, ∃ y : Ambient, y ∈ Aw w ∧ Submodule.Quotient.mk y = x N) →
      (∀ (N M : ℕ), N ≤ M → ∀ y : Ambient,
        Submodule.Quotient.mk y = x M → Submodule.Quotient.mk y = x N) →
      ∃! a : Coeff w, Φ w a = x := by
  classical
  intro Index Coeff Ambient e Aw FN Φ w x hx hcomp
  let E0 := {j : J // ε j = 0}
  let E1 := {j : J // ε j = 1}
  let bP : Module.Basis (E0 →₀ ℕ) ℂ (MvPolynomial E0 ℂ) := MvPolynomial.basisMonomials _ _
  let bE : Module.Basis (Finset E1) ℂ (ExteriorAlgebra ℂ (E1 →₀ ℂ)) := (Finsupp.basisSingleOne (R := ℂ) (ι := E1)).ExteriorAlgebra
  let bB := bP.tensorProduct bE
  let pairOf : Index → (E0 →₀ ℕ) × Finset E1 := fun I => (I.1.subtypeDomain fun j => ε j = 0, Finset.univ.filter fun j : E1 => I.1 j.1 = 1)
  let coeff (I : Index) : Ambient →ₗ[ℂ] R :=
    (TensorProduct.rid ℂ R).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (bB.coord (pairOf I))
  have hZ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hpairInj : Function.Injective pairOf := by
    intro I K h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    rcases hZ (ε j) with hj | hj
    · have h1' : I.1.subtypeDomain (fun j => ε j = 0) ⟨j, hj⟩ =
          K.1.subtypeDomain (fun j => ε j = 0) ⟨j, hj⟩ :=
        congrArg (fun f : E0 →₀ ℕ => f ⟨j, hj⟩) h1
      rwa [Finsupp.subtypeDomain_apply, Finsupp.subtypeDomain_apply] at h1'
    · have h2' : (Finset.univ.filter fun j : E1 => I.1 j.1 = 1) =
          Finset.univ.filter fun j : E1 => K.1 j.1 = 1 := h2
      have hmem : (⟨j, hj⟩ : E1) ∈ Finset.univ.filter (fun j : E1 => I.1 j.1 = 1) ↔
          (⟨j, hj⟩ : E1) ∈ Finset.univ.filter (fun j : E1 => K.1 j.1 = 1) := by rw [h2']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hleI := I.2 j hj
      have hleK := K.2 j hj
      omega
  have heB (K : Index) : bB (pairOf K) = e K :=
    Module.Basis.tensorProduct_apply' bP bE (pairOf K)
  have hπ (I K : Index) (r : R) : coeff I (r ⊗ₜ[ℂ] e K) = if K = I then r else 0 := by
    have h1 : coeff I (r ⊗ₜ[ℂ] e K) = (bB.coord (pairOf I) (e K)) • r := by
      have hmt : TensorProduct.map LinearMap.id (bB.coord (pairOf I)) (r ⊗ₜ[ℂ] e K) =
          r ⊗ₜ[ℂ] (bB.coord (pairOf I) (e K)) := TensorProduct.map_tmul _ _ _ _
      simp only [coeff, LinearMap.comp_apply, LinearEquiv.coe_coe, hmt, TensorProduct.rid_tmul]
    rw [h1, ← heB K]
    by_cases h : K = I
    · subst h; simp [Module.Basis.coord_apply]
    · have hne : pairOf K ≠ pairOf I := fun hp => h (hpairInj hp)
      simp [Module.Basis.coord_apply, h, hne]
  have hπA (I : Index) (y : Ambient) (hy : y ∈ Aw w) : coeff I y ∈ 𝒜 (w - Finsupp.weight d I.1) := by
    have hle : Aw w ≤ (𝒜 (w - Finsupp.weight d I.1)).comap (coeff I) := by
      apply Submodule.span_le.mpr
      rintro z ⟨K, r, hr, rfl⟩
      show coeff I (r ⊗ₜ[ℂ] e K) ∈ 𝒜 (w - Finsupp.weight d I.1)
      by_cases h : K = I
      · subst h; rwa [hπ, ite_eq_left rfl]
      · rw [hπ, ite_eq_right h]; exact Submodule.zero_mem _
    exact hle hy
  have hπFN (I : Index) (N : ℕ) (hN : I.1.degree < N) (y : Ambient) (hy : y ∈ FN N) : coeff I y = 0 := by
    have hle : FN N ≤ LinearMap.ker (coeff I) := by
      apply Submodule.span_le.mpr
      rintro z ⟨K, hKdeg, r, rfl⟩
      show coeff I (r ⊗ₜ[ℂ] e K) = 0
      rw [hπ, ite_eq_right (show K ≠ I from fun h => (not_le.mpr hN) (h ▸ hKdeg))]
    exact LinearMap.mem_ker.mp (hle hy)
  let truncSet (n : ℕ) :=
    (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : J => n)).filter
      (fun I : J →₀ ℕ => I.degree < n)
  let truncSum (c : Coeff w) (n : ℕ) : Ambient :=
    ∑ I ∈ truncSet n, if h : ∀ j, ε j = 1 → I j ≤ 1 then
      ((c ⟨I, h⟩ : R) ⊗ₜ[ℂ] e ⟨I, h⟩) else 0
  have hΦ (c : Coeff w) (n : ℕ) : Φ w c n = Submodule.Quotient.mk (truncSum c n) := rfl
  have htruncMem (n : ℕ) (I : J →₀ ℕ) : I ∈ truncSet n ↔ I.degree < n :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_Iic.mpr (by intro j; change I j ≤ n; exact (Finsupp.le_degree j I).trans h.le), h⟩⟩
  have htruncMemAw (c : Coeff w) (n : ℕ) : truncSum c n ∈ Aw w := by
    change truncSum c n ∈ Submodule.span ℂ _
    dsimp only [truncSum, truncSet]
    apply Submodule.sum_mem
    intro F hF
    by_cases h : ∀ j, ε j = 1 → F j ≤ 1
    · simp only [dite_eq_left h]
      apply Submodule.subset_span
      exact ⟨⟨F, h⟩, (c ⟨F, h⟩ : R), (c ⟨F, h⟩).property, rfl⟩
    · simp only [dite_eq_right h]
      exact Submodule.zero_mem _
  have hπ_trunc (c : Coeff w) (n : ℕ) (I : Index) (hI : I.1.degree < n) :
      coeff I (truncSum c n) = (c I : R) := by
    have hmem : I.1 ∈ truncSet n := (htruncMem n I.1).mpr hI
    show coeff I (∑ F ∈ truncSet n, if h : ∀ j, ε j = 1 → F j ≤ 1 then ((c ⟨F, h⟩ : R) ⊗ₜ[ℂ] e ⟨F, h⟩) else 0) = (c I : R)
    rw [map_sum, Finset.sum_eq_single I.1]
    · have hterm : (if h : ∀ j, ε j = 1 → I.1 j ≤ 1 then ((c ⟨I.1, h⟩ : R) ⊗ₜ[ℂ] e ⟨I.1, h⟩) else 0) = ((c I : R) ⊗ₜ[ℂ] e I) := by
        rw [dite_eq_left I.2]
      rw [hterm, hπ, ite_eq_left rfl]
    · intro F _ hFne
      by_cases hFadm : ∀ j, ε j = 1 → F j ≤ 1
      · rw [dite_eq_left hFadm, hπ,
          ite_eq_right (fun h => hFne (congrArg Subtype.val h))]
      · rw [dite_eq_right hFadm, map_zero]
    · intro h; exact absurd hmem h
  have hrep : ∀ y ∈ Aw w, ∃ s : Finset Index,
      y = ∑ K ∈ s, (coeff K y) ⊗ₜ[ℂ] e K ∧ ∀ K ∉ s, coeff K y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨K, r, _hr, rfl⟩ := hz
      refine ⟨{K}, by simp [hπ], fun K' hK' => ?_⟩
      rw [hπ]
      exact ite_eq_right (fun h => hK' (Finset.mem_singleton.mpr h.symm))
    | zero => exact ⟨∅, by simp⟩
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, hz₁⟩ := ih₁
      obtain ⟨s₂, hs₂, hz₂⟩ := ih₂
      have e1 : (∑ K ∈ s₁ ∪ s₂, (coeff K z₁) ⊗ₜ[ℂ] e K) = z₁ := by
        conv_rhs => rw [hs₁]
        symm
        apply Finset.sum_subset Finset.subset_union_left
        intro K _ hK
        rw [hz₁ K hK, TensorProduct.zero_tmul]
      have e2 : (∑ K ∈ s₁ ∪ s₂, (coeff K z₂) ⊗ₜ[ℂ] e K) = z₂ := by
        conv_rhs => rw [hs₂]
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro K _ hK
        rw [hz₂ K hK, TensorProduct.zero_tmul]
      have esum : (∑ K ∈ s₁ ∪ s₂, (coeff K (z₁ + z₂)) ⊗ₜ[ℂ] e K) = z₁ + z₂ := by
        have hcong : (∑ K ∈ s₁ ∪ s₂, (coeff K (z₁ + z₂)) ⊗ₜ[ℂ] e K) =
            (∑ K ∈ s₁ ∪ s₂, (coeff K z₁) ⊗ₜ[ℂ] e K) +
              (∑ K ∈ s₁ ∪ s₂, (coeff K z₂) ⊗ₜ[ℂ] e K) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun K _ => by
            rw [map_add, TensorProduct.add_tmul]
        rw [hcong, e1, e2]
      refine ⟨s₁ ∪ s₂, esum.symm, fun K hK => ?_⟩
      rw [map_add, hz₁ K (fun h => hK (Finset.mem_union_left _ h)),
        hz₂ K (fun h => hK (Finset.mem_union_right _ h)), add_zero]
    | smul c z _ ih =>
      obtain ⟨s, hs, hz⟩ := ih
      have hcong : (∑ K ∈ s, (coeff K (c • z)) ⊗ₜ[ℂ] e K) = c • z := by
        calc (∑ K ∈ s, (coeff K (c • z)) ⊗ₜ[ℂ] e K)
            = ∑ K ∈ s, c • ((coeff K z) ⊗ₜ[ℂ] e K) :=
              Finset.sum_congr rfl fun K _ => by
                rw [map_smul, ← TensorProduct.smul_tmul']
          _ = c • z := by
              rw [← Finset.smul_sum]
              exact congrArg (c • ·) hs.symm
      refine ⟨s, hcong.symm, fun K hK => by
        rw [map_smul, hz K hK, smul_zero]⟩
  let yOf : Index → Ambient := fun I => Classical.choose (hx (I.1.degree + 1))
  have hyAw : ∀ I, yOf I ∈ Aw w :=
    fun I => (Classical.choose_spec (hx (I.1.degree + 1))).1
  have hymkOf : ∀ I, Submodule.Quotient.mk (yOf I) = x (I.1.degree + 1) :=
    fun I => (Classical.choose_spec (hx (I.1.degree + 1))).2
  let a : Coeff w := fun I => ⟨coeff I (yOf I), hπA I (yOf I) (hyAw I)⟩
  have haI (I : Index) : (a I : R) = coeff I (yOf I) := rfl
  have hA (I : Index) (N : ℕ) (hN : I.1.degree < N) (y : Ambient) (hymk : Submodule.Quotient.mk y = x N) : coeff I y = (a I : R) := by
    have hstep : ∀ (M : ℕ) (hM : I.1.degree < M) (u v : Ambient),
        Submodule.Quotient.mk u = x M → Submodule.Quotient.mk v = x M → coeff I u = coeff I v := by
      intro M hM u v hu hv
      have hEq : (Submodule.Quotient.mk (p := FN M) u : Ambient ⧸ FN M) =
          Submodule.Quotient.mk (p := FN M) v := hu.trans hv.symm
      have hd : coeff I (u - v) = 0 :=
        hπFN I M hM (u - v) ((Submodule.Quotient.eq (FN M)).mp hEq)
      rwa [map_sub, sub_eq_zero] at hd
    obtain ⟨z, _, hzmk⟩ := hx (max N (I.1.degree + 1))
    have hzN : Submodule.Quotient.mk z = x N :=
      hcomp N _ (le_max_left _ _) z hzmk
    have hzD : Submodule.Quotient.mk z = x (I.1.degree + 1) :=
      hcomp (I.1.degree + 1) _ (le_max_right _ _) z hzmk
    have e1 : coeff I y = coeff I z := hstep N hN y z hymk hzN
    have e2 : coeff I z = coeff I (yOf I) :=
      hstep (I.1.degree + 1) (Nat.lt_succ_self _) z (yOf I) hzD (hymkOf I)
    rw [e1, e2, haI]
  have hkey (N : ℕ) (y : Ambient) (hy : y ∈ Aw w) (hymk : Submodule.Quotient.mk y = x N) : y - truncSum a N ∈ FN N := by
    have hu : y - truncSum a N ∈ Aw w := (Aw w).sub_mem hy (htruncMemAw a N)
    obtain ⟨s, hs, _hvan⟩ := hrep _ hu
    rw [hs]
    apply Submodule.sum_mem
    intro K _
    by_cases hdeg : K.1.degree < N
    · have h1 : coeff K y = (a K : R) := hA K N hdeg y hymk
      have h2 : coeff K (truncSum a N) = (a K : R) := hπ_trunc a N K hdeg
      have h3 : coeff K (y - truncSum a N) = 0 := by
        rw [map_sub, h1, h2, sub_self]
      rw [h3, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨K, Nat.le_of_not_lt hdeg, coeff K (y - truncSum a N), rfl⟩
  refine ⟨a, ?_, ?_⟩
  · funext N
    rw [hΦ a N]
    obtain ⟨y, hy, hymk⟩ := hx N
    rw [← hymk]
    refine (Submodule.Quotient.eq (FN N)).mpr ?_
    have h := (FN N).smul_mem (-1 : ℂ) (hkey N y hy hymk)
    rwa [neg_one_smul, neg_sub] at h
  · intro b hb
    funext I
    apply Subtype.ext
    have hN : I.1.degree < I.1.degree + 1 := Nat.lt_succ_self _
    have e1 : coeff I (truncSum b (I.1.degree + 1)) = (a I : R) :=
      hA I (I.1.degree + 1) hN _ ((hΦ b (I.1.degree + 1)).symm.trans
        (congrFun hb (I.1.degree + 1)))
    have e2 : coeff I (truncSum b (I.1.degree + 1)) = (b I : R) :=
      hπ_trunc b _ I hN
    rw [e2] at e1
    exact e1
