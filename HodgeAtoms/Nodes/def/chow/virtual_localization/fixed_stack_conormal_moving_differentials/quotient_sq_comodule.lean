module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge.ideal_api.api
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.TensorProduct.MapLinear
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.quotient_sq_comodule.fixed_point_ideal_api.api

public section

open TauCeti
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Let `I` be an ideal of a comodule algebra `B` over a group algebra which contains the ideal of
the fixed points and is contained in its sum with `I ^ 2`. Then `B ⧸ I ^ 2` is a comodule algebra
with the induced weight components, and its ideal of fixed points is the image of `I`. -/
theorem exists_comoduleAlgebra_quotient_sq {k B Λ : Type u} [CommRing k] [CommRing B] [Algebra k B]
    [AddCommGroup Λ] [ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) B] (I : Ideal B)
    (h₁ : Comodule.fixedPointIdeal k (Multiplicative Λ) B ≤ I)
    (h₂ : I ≤ Comodule.fixedPointIdeal k (Multiplicative Λ) B ⊔ I ^ 2) :
    ∃ _ : ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2),
      Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I ∧
      ∀ (χ : Multiplicative Λ) (b : B),
        Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) χ (Ideal.Quotient.mk (I ^ 2) b) =
          Ideal.Quotient.mk (I ^ 2) (Comodule.weightProj k (Multiplicative Λ) B χ b) := by
  have hgraded : ∀ a ∈ I, ∀ χ : Multiplicative Λ,
      Comodule.weightProj k (Multiplicative Λ) B χ a ∈ I := by
    intro a ha χ
    by_cases hχ : χ = 1
    · subst hχ
      have hsub := h₁ (Comodule.sub_weightProj_one_mem_fixedPointIdeal
        (R := k) (M := Multiplicative Λ) (A := B) a)
      have hmem := I.sub_mem ha hsub
      have heq : Comodule.weightProj k (Multiplicative Λ) B 1 a =
          a - (a - Comodule.weightProj k (Multiplicative Λ) B 1 a) := by abel
      rw [heq]
      exact hmem
    · exact h₁ (Comodule.weightProj_mem_fixedPointIdeal hχ a)
  have hIcoact : ∀ a ∈ I,
      Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) a ∈
        I.map (Algebra.TensorProduct.includeLeft :
          B →ₐ[k] B ⊗[k] MonoidAlgebra k (Multiplicative Λ)) := by
    intro a ha
    have hsum : Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) a =
        (Comodule.weightDecomposition k (Multiplicative Λ) B a).sum
          (fun χ w => Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) w) := by
      conv_lhs => rw [← Comodule.weightDecomposition_sum
        (R := k) (G := Multiplicative Λ) (V := B) a]
      rw [map_finsuppSum]
    rw [hsum]
    simp only [Finsupp.sum, Comodule.weightDecomposition_apply]
    apply sum_mem
    intro χ _
    rw [Comodule.coact_weightProj]
    have hw : Comodule.weightProj k (Multiplicative Λ) B χ a ∈ I := hgraded a ha χ
    have hmem : Algebra.TensorProduct.includeLeft
        (Comodule.weightProj k (Multiplicative Λ) B χ a) ∈
        I.map (Algebra.TensorProduct.includeLeft :
          B →ₐ[k] B ⊗[k] MonoidAlgebra k (Multiplicative Λ)) :=
      Ideal.mem_map_of_mem _ hw
    rw [Algebra.TensorProduct.includeLeft_apply] at hmem
    have hterm : (Comodule.weightProj k (Multiplicative Λ) B χ a) ⊗ₜ[k]
          (MonoidAlgebra.single χ (1 : k)) =
        ((Comodule.weightProj k (Multiplicative Λ) B χ a) ⊗ₜ[k]
          (1 : MonoidAlgebra k (Multiplicative Λ))) *
          ((1 : B) ⊗ₜ[k] MonoidAlgebra.single χ (1 : k)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hterm]
    exact Ideal.mul_mem_right _ _ hmem
  have hI2coact : ∀ a ∈ I ^ 2,
      Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) a ∈
        (I ^ 2).map (Algebra.TensorProduct.includeLeft :
          B →ₐ[k] B ⊗[k] MonoidAlgebra k (Multiplicative Λ)) := by
    intro a ha
    have hmap : I.map (ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k (Multiplicative Λ)) B) ≤
        I.map (Algebra.TensorProduct.includeLeft :
          B →ₐ[k] B ⊗[k] MonoidAlgebra k (Multiplicative Λ)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, ComoduleAlgebra.coactAlgHom_apply]
      exact hIcoact x hx
    have hpow : (I.map (ComoduleAlgebra.coactAlgHom k
          (MonoidAlgebra k (Multiplicative Λ)) B)) ^ 2 ≤
        (I.map (Algebra.TensorProduct.includeLeft :
          B →ₐ[k] B ⊗[k] MonoidAlgebra k (Multiplicative Λ))) ^ 2 :=
      pow_le_pow_left' hmap 2
    have hmem1 : ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k (Multiplicative Λ)) B a ∈
        (I.map (ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k (Multiplicative Λ)) B)) ^ 2 := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ha
    have hmem := hpow hmem1
    rw [← Ideal.map_pow, ComoduleAlgebra.coactAlgHom_apply] at hmem
    exact hmem
  letI instQ := ComoduleAlgebra.quotient (I ^ 2) hI2coact
  have hQw : ∀ (χ : Multiplicative Λ) (b : B),
      Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) χ (Ideal.Quotient.mk (I ^ 2) b) =
        Ideal.Quotient.mk (I ^ 2) (Comodule.weightProj k (Multiplicative Λ) B χ b) := by
    intro χ b
    simp only [Comodule.weightProj_apply, ComoduleAlgebra.quotient_coact_mk,
      Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
      LinearMap.tensorComponent_map, LinearMap.comp_id,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
  have hQfixed : Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) =
      firstOrderIdeal I := by
    rw [firstOrderIdeal_eq_map, comoduleFixedPointIdeal_eq_span]
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro y hy
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, SetLike.mem_coe] at hy
      obtain ⟨χ, hχ, hy⟩ := hy
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← Comodule.weightProj_of_mem hy, hQw χ b]
      exact Ideal.mem_map_of_mem _ (h₁ (Comodule.weightProj_mem_fixedPointIdeal hχ b))
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨x, hxF, y, hyI2, hxy⟩ := Submodule.mem_sup.mp (h₂ ha)
      rw [Ideal.mem_comap]
      have hy0 : Ideal.Quotient.mk (I ^ 2) y = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hyI2
      have hπ : Ideal.Quotient.mk (I ^ 2) a = Ideal.Quotient.mk (I ^ 2) x := by
        rw [← hxy, map_add, hy0, add_zero]
      rw [hπ]
      rw [comoduleFixedPointIdeal_eq_span] at hxF
      rw [← comoduleFixedPointIdeal_eq_span]
      refine Submodule.span_induction (p := fun x _ => Ideal.Quotient.mk (I ^ 2) x ∈
        Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2)) ?_ ?_ ?_ ?_ hxF
      · intro x hx
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, SetLike.mem_coe]
          at hx
        obtain ⟨χ, hχ, hx⟩ := hx
        apply Comodule.weightSpace_subset_fixedPointIdeal hχ
        rw [SetLike.mem_coe, Comodule.mem_weightSpace]
        have hxeq : Comodule.coact (R := k) (C := MonoidAlgebra k (Multiplicative Λ)) x =
            x ⊗ₜ[k] MonoidAlgebra.single χ (1 : k) := Comodule.mem_weightSpace.mp hx
        simp only [ComoduleAlgebra.quotient_coact_mk, hxeq,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      · simp
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro r x _ hx
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx
  exact ⟨instQ, hQfixed, hQw⟩

end HodgeAtoms
