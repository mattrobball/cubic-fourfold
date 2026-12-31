module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.graded_conormal_diff
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.graded_conormal_diff.api

public noncomputable section

open scoped TensorProduct DirectSum
open TauCeti

namespace HodgeAtoms

universe u

section ComoduleGraded

variable {k : Type u} [CommRing k] {Λ : Type u} [AddCommGroup Λ] [DecidableEq Λ]
variable {B : Type u} [CommRing B] [Algebra k B]
variable [ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) B]

/-- The `Λ`-indexed family of weight submodules of a `k[Multiplicative Λ]`-comodule algebra `B`. -/
def comoduleWeightSubmodule (k : Type u) [CommRing k] (Λ : Type u) [AddCommGroup Λ]
    (B : Type u) [CommRing B] [Algebra k B]
    [ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) B] : Λ → Submodule k B :=
  fun χ => Comodule.weightSpace k (Multiplicative Λ) B (Multiplicative.ofAdd χ)

/-- `comoduleWeightSubmodule` is a graded monoid. -/
instance comoduleWeightSubmodule_gradedMonoid :
    SetLike.GradedMonoid (comoduleWeightSubmodule k Λ B) where
  one_mem := by
    show (1 : B) ∈ Comodule.weightSpace k (Multiplicative Λ) B (Multiplicative.ofAdd 0)
    rw [Comodule.mem_weightSpace, ComoduleAlgebra.coact_one]
    simp [Algebra.TensorProduct.one_def, ← MonoidAlgebra.one_def]
  mul_mem {χ ψ a b} ha hb := by
    show a * b ∈ Comodule.weightSpace k (Multiplicative Λ) B (Multiplicative.ofAdd (χ + ψ))
    rw [Comodule.mem_weightSpace, ComoduleAlgebra.coact_mul]
    have ha' : Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) a =
        a ⊗ₜ[k] MonoidAlgebra.single (Multiplicative.ofAdd χ) (1 : k) :=
      Comodule.mem_weightSpace.mp ha
    have hb' : Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) b =
        b ⊗ₜ[k] MonoidAlgebra.single (Multiplicative.ofAdd ψ) (1 : k) :=
      Comodule.mem_weightSpace.mp hb
    rw [ha', hb', Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_one,
      ofAdd_add]

/-- `comoduleWeightSubmodule` gives an internal direct-sum `GradedAlgebra` structure on `B`. -/
def comoduleWeightSubmodule_gradedAlgebra :
    GradedAlgebra (comoduleWeightSubmodule k Λ B) := by
  have hInd : iSupIndep (comoduleWeightSubmodule k Λ B) := by
    have h := Comodule.iSupIndep_weightSpace k (Multiplicative Λ) B
    intro χ
    have hχ := h (Multiplicative.ofAdd χ)
    have hEq : (⨆ (ψ : Λ) (_ : ψ ≠ χ), comoduleWeightSubmodule k Λ B ψ) =
        (⨆ (g : Multiplicative Λ) (_ : g ≠ Multiplicative.ofAdd χ),
          Comodule.weightSpace k (Multiplicative Λ) B g) := by
      apply le_antisymm
      · refine iSup₂_le fun ψ hψ => ?_
        exact le_iSup₂_of_le (Multiplicative.ofAdd ψ)
          (fun heq => hψ (Multiplicative.ofAdd.injective heq)) le_rfl
      · refine iSup₂_le fun g hg => ?_
        exact le_iSup₂_of_le (Multiplicative.toAdd g)
          (fun heq => hg (by rw [← heq, ofAdd_toAdd])) (by simp [comoduleWeightSubmodule])
    rw [hEq]
    exact hχ
  have hTop : (⨆ χ : Λ, comoduleWeightSubmodule k Λ B χ) = ⊤ := by
    have h := Comodule.iSup_weightSpace_eq_top k (Multiplicative Λ) B
    rw [← h]
    apply le_antisymm
    · refine iSup_le fun χ => le_iSup_of_le (Multiplicative.ofAdd χ) le_rfl
    · refine iSup_le fun g => le_iSup_of_le (Multiplicative.toAdd g) (by simp [comoduleWeightSubmodule])
  exact DirectSum.IsInternal.gradedAlgebra
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hInd, hTop⟩)

/-- The `movingIdeal` of `comoduleWeightSubmodule` coincides with `Comodule.fixedPointIdeal`. -/
theorem movingIdeal_comoduleWeightSubmodule_eq_fixedPointIdeal :
    movingIdeal (comoduleWeightSubmodule k Λ B) =
      Comodule.fixedPointIdeal k (Multiplicative Λ) B := by
  classical
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
  have hmem_ne : ∀ {g : Multiplicative Λ}, g ≠ 1 → ∀ a : B,
      Comodule.weightProj k (Multiplicative Λ) B g a ∈
        movingIdeal (comoduleWeightSubmodule k Λ B) := by
    intro g hg a
    have hne : Multiplicative.toAdd g ≠ 0 := by
      intro h0
      apply hg
      rw [← ofAdd_toAdd g, h0]
      rfl
    have hmem : Comodule.weightProj k (Multiplicative Λ) B g a ∈
        comoduleWeightSubmodule k Λ B (Multiplicative.toAdd g) := by
      show Comodule.weightProj k (Multiplicative Λ) B g a ∈
        Comodule.weightSpace k (Multiplicative Λ) B (Multiplicative.ofAdd (Multiplicative.toAdd g))
      rw [ofAdd_toAdd]
      exact Comodule.weightProj_mem_weightSpace g a
    exact mem_movingIdeal_of_ne_zero (comoduleWeightSubmodule k Λ B) hne hmem
  have hdiff : ∀ a : B, a - Comodule.weightProj k (Multiplicative Λ) B 1 a ∈
      movingIdeal (comoduleWeightSubmodule k Λ B) := by
    intro a
    have hsum : a = ∑ g ∈ (Comodule.weightDecomposition k (Multiplicative Λ) B a).support,
        Comodule.weightDecomposition k (Multiplicative Λ) B a g := by
      have h := Comodule.weightDecomposition_sum (R := k) (G := Multiplicative Λ) (V := B) a
      rw [Finsupp.sum] at h
      exact h.symm
    have hdiff_eq : a - Comodule.weightDecomposition k (Multiplicative Λ) B a 1 =
        ∑ g ∈ (Comodule.weightDecomposition k (Multiplicative Λ) B a).support.erase 1,
          Comodule.weightDecomposition k (Multiplicative Λ) B a g := by
      by_cases hmem1 : (1 : Multiplicative Λ) ∈
          (Comodule.weightDecomposition k (Multiplicative Λ) B a).support
      · nth_rewrite 1 [hsum]
        rw [← Finset.add_sum_erase _ _ hmem1, add_sub_cancel_left]
      · have hz : Comodule.weightDecomposition k (Multiplicative Λ) B a 1 = 0 :=
          Finsupp.notMem_support_iff.mp hmem1
        rw [hz, sub_zero, Finset.erase_eq_of_notMem hmem1, ← hsum]
    rw [← Comodule.weightDecomposition_apply (R := k) (G := Multiplicative Λ) (V := B) a
      (1 : Multiplicative Λ), hdiff_eq]
    refine Ideal.sum_mem _ fun g hg => ?_
    rw [Comodule.weightDecomposition_apply (R := k) (G := Multiplicative Λ) (V := B)]
    exact hmem_ne (Finset.ne_of_mem_erase hg) a
  apply le_antisymm
  · rw [movingIdeal_eq_span, Ideal.span_le]
    rintro b ⟨χ, hχ, hb⟩
    have hne : Multiplicative.ofAdd χ ≠ 1 := by
      intro h1
      apply hχ
      have h2 := congrArg Multiplicative.toAdd h1
      simpa using h2
    exact Comodule.weightSpace_subset_fixedPointIdeal hne hb
  · -- The fixed-point ideal is contained in `movingIdeal` by the kernel characterization:
    -- the quotient map to `B ⧸ movingIdeal` kills every nontrivial weight component.
    have hf1 : ∀ a : B, Ideal.Quotient.mkₐ k (movingIdeal (comoduleWeightSubmodule k Λ B))
        (Comodule.weightProj k (Multiplicative Λ) B 1 a) =
        Ideal.Quotient.mkₐ k (movingIdeal (comoduleWeightSubmodule k Λ B)) a := by
      intro a
      have h0 : Ideal.Quotient.mkₐ k (movingIdeal (comoduleWeightSubmodule k Λ B))
          (a - Comodule.weightProj k (Multiplicative Λ) B 1 a) = 0 := by
        simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (hdiff a)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have hfne : ∀ {g : Multiplicative Λ}, g ≠ 1 → ∀ a : B,
        Ideal.Quotient.mkₐ k (movingIdeal (comoduleWeightSubmodule k Λ B))
          (Comodule.weightProj k (Multiplicative Λ) B g a) = 0 := by
      intro g hg a
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (hmem_ne hg a)
    have hker_eq : RingHom.ker (Ideal.Quotient.mkₐ k
        (movingIdeal (comoduleWeightSubmodule k Λ B))).toRingHom =
        movingIdeal (comoduleWeightSubmodule k Λ B) := by
      ext x
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simpa using Ideal.Quotient.eq_zero_iff_mem
        (I := movingIdeal (comoduleWeightSubmodule k Λ B)) (a := x)
    rw [← hker_eq]
    refine (Comodule.fixedPointIdeal_le_ker_iff _).mpr ?_
    intro a
    rw [Comodule.coact_eq_symm_weightDecomposition,
      ← Finsupp.sum_single (Comodule.weightDecomposition k (Multiplicative Λ) B a), Finsupp.sum]
    simp only [map_sum]
    rw [Finset.sum_eq_single 1]
    · simp [Comodule.tensorCoeffEquiv_symm_single, hf1, ← MonoidAlgebra.one_def]
    · intro g _ hg
      simp [Comodule.tensorCoeffEquiv_symm_single, hfne hg]
    · intro h1
      have hz : Comodule.weightProj k (Multiplicative Λ) B 1 a = 0 := by
        rw [← Comodule.weightDecomposition_apply (R := k) (G := Multiplicative Λ) (V := B) a
          (1 : Multiplicative Λ)]
        exact Finsupp.notMem_support_iff.mp h1
      simp [Comodule.tensorCoeffEquiv_symm_single, hz]

/-- The weight-zero component of `comoduleWeightSubmodule_gradedAlgebra` agrees with
`Comodule.weightProj k (Multiplicative Λ) B 1`. -/
theorem weightZeroProj_comoduleWeightSubmodule_eq (b : B) :
    letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
    (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b (0 : Λ) : B) =
      Comodule.weightProj k (Multiplicative Λ) B (1 : Multiplicative Λ) b := by
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
  classical
  have hsum : b = ∑ χ ∈ (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b).support,
      (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b χ : B) :=
    (DirectSum.sum_support_decompose (comoduleWeightSubmodule k Λ B) b).symm
  have h := congrArg (Comodule.weightProj k (Multiplicative Λ) B 1) hsum
  rw [map_sum] at h
  rw [h, Finset.sum_eq_single (0 : Λ)]
  · have hmem : (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b (0 : Λ) : B) ∈
        Comodule.weightSpace k (Multiplicative Λ) B 1 := by
      simpa [comoduleWeightSubmodule] using
        (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b (0 : Λ)).2
    exact (Comodule.weightProj_of_mem hmem).symm
  · intro χ _ hχ
    refine Comodule.weightProj_of_mem_of_ne (g := Multiplicative.ofAdd χ) ?_ ?_
    · intro h1
      apply hχ
      have h2 := congrArg Multiplicative.toAdd h1
      simpa using h2.symm
    · simpa [comoduleWeightSubmodule] using
        (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b χ).2
  · intro h0
    have hz0 : DirectSum.decompose (comoduleWeightSubmodule k Λ B) b (0 : Λ) = 0 :=
      DFinsupp.notMem_support_iff.mp h0
    have hz : (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b (0 : Λ) : B) = 0 := by
      simpa using congrArg (fun x : comoduleWeightSubmodule k Λ B (0 : Λ) => (x : B)) hz0
    simp [hz]

/-- For a `k[Multiplicative Λ]`-comodule algebra `B` with fixed-point ideal `I`, every
weight-zero element of `I` lies in `I²`. -/
theorem fixedPointIdeal_weightZero_le_sq :
    ∀ x ∈ Comodule.fixedPointIdeal k (Multiplicative Λ) B,
      x ∈ Comodule.weightSpace k (Multiplicative Λ) B 1 →
      x ∈ (Comodule.fixedPointIdeal k (Multiplicative Λ) B) ^ 2 := by
  classical
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
  intro x hx hx0
  rw [← movingIdeal_comoduleWeightSubmodule_eq_fixedPointIdeal] at hx ⊢
  have hx0' : x ∈ comoduleWeightSubmodule k Λ B 0 := by
    simpa [comoduleWeightSubmodule] using hx0
  exact movingIdeal_weightZero_le_sq (comoduleWeightSubmodule k Λ B) hx hx0'

/-- For a `k[Multiplicative Λ]`-comodule algebra `B` with fixed-point ideal `I`, the
algebraic conormal differential `I/I² → (B/I) ⊗_B Ω[B⁄k]` is injective. -/
theorem fixedPointIdeal_conormalDiff_injective :
    letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
    Function.Injective (movingIdealCotangentToTensorUnit (comoduleWeightSubmodule k Λ B)) := by
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
  exact movingIdeal_conormalDiff_injective (comoduleWeightSubmodule k Λ B)

/-- Every moving generator `1 ⊗ d b - 1 ⊗ d (weightProj 1 b)` in `(B/I) ⊗_B Ω[B⁄k]` lies in
the range of the algebraic conormal differential. -/
theorem fixedPointIdeal_tmul_D_sub_weightProj_one_mem_range (b : B) :
    letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
    let I := movingIdeal (comoduleWeightSubmodule k Λ B)
    ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b -
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (Comodule.weightProj k (Multiplicative Λ) B 1 b)) ∈
      LinearMap.range (movingIdealCotangentToTensorUnit (comoduleWeightSubmodule k Λ B)) := by
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B)
  rw [← weightZeroProj_comoduleWeightSubmodule_eq (k := k) (Λ := Λ) (B := B) b]
  refine ⟨(movingIdeal (comoduleWeightSubmodule k Λ B)).toCotangent
    ⟨b - (DirectSum.decompose (comoduleWeightSubmodule k Λ B) b (0 : Λ) : B),
      sub_decompose_zero_mem_movingIdeal (comoduleWeightSubmodule k Λ B) b⟩, ?_⟩
  rw [movingIdealCotangentToTensorUnit_toCotangent]
  simp [Ideal.Quotient.mk_eq_mk, TensorProduct.tmul_sub]

end ComoduleGraded

end HodgeAtoms
