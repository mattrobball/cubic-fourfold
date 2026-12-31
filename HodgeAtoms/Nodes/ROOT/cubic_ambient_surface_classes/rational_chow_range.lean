module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

open scoped Classical in
/-- A linear map out of the rational Chow group of `k`-cycles on a compact locally Noetherian
scheme lands in a subspace as soon as the class of every integral `k`-dimensional subvariety does. -/
@[blueprint "rational_chow_range_le_of_integral"]
theorem rationalChowRangeLeOfIntegral (Z : Scheme.{0}) [IsLocallyNoetherian Z] [CompactSpace Z]
    (k : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (φ : TensorProduct ℤ ℚ (ChowGroup Z k) →ₗ[ℚ] V) (S : Submodule ℚ V)
    (hgen : ∀ D : pointsOfDimension Z k, Submodule.span ℚ {φ ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
      (⟨Function.locallyFinsuppWithin.single D.1 1,
        Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension Z k))} ≤ S) :
    LinearMap.range φ ≤ S := by
  have hcycle : ∀ α : cyclesOfDimension Z k,
      φ ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α) ∈ S := by
    intro α
    have hfin : (α.1 : Z → ℤ).support.Finite := by
      simpa using (LocallyFiniteSupport.finite_inter_support_of_isCompact
        (Function.locallyFinsupp.locallyFiniteSupport α.1)
        (CompactSpace.isCompact_univ : IsCompact (Set.univ : Set Z)))
    have hmem : ∀ x : hfin.toFinset, x.1 ∈ pointsOfDimension Z k := fun x =>
      (mem_cyclesOfDimension_iff.1 α.2) (hfin.mem_toFinset.1 x.2)
    let g (x : hfin.toFinset) : cyclesOfDimension Z k :=
      ⟨Function.locallyFinsuppWithin.single x.1 1,
        Chow.single_mem_cyclesOfDimension (hmem x)⟩
    have hα : α = ∑ x, (α.1 x.1) • g x := by
      apply Subtype.ext
      change _ = (cyclesOfDimension Z k).subtype (∑ x, (α.1 x.1) • g x)
      rw [map_sum]
      ext w
      simp only [map_zsmul, AddSubgroup.subtype_apply, g,
        Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
        Function.locallyFinsuppWithin.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hw : w ∈ hfin.toFinset
      · rw [Finset.sum_eq_single (⟨w, hw⟩ : hfin.toFinset)]
        · simp
        · intro y _ hy
          exact ite_eq_right (fun (h : w = y.1) => hy (Subtype.ext h.symm))
        · simp
      · have h0 : (α.1 : Z → ℤ) w = 0 := by
          simpa using hw
        rw [h0]
        symm
        apply Finset.sum_eq_zero
        intro y _
        exact ite_eq_right (fun (h : w = y.1) => hw (h ▸ y.2))
    rw [hα, map_sum, TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_zsmul, TensorProduct.tmul_smul, map_zsmul]
    exact Submodule.smul_of_tower_mem _ _
      ((Submodule.span_singleton_le_iff_mem _ _).1 (hgen ⟨x.1, hmem x⟩))
  rintro _ ⟨x, rfl⟩
  refine TensorProduct.inductionOn
    (motive := fun x => φ x ∈ S) x ?_ ?_
  · intro q c
    obtain ⟨α, rfl⟩ := cycleClass_surjective c
    have : q ⊗ₜ[ℤ] cycleClass α = q • ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (hcycle α)
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end HodgeAtoms
