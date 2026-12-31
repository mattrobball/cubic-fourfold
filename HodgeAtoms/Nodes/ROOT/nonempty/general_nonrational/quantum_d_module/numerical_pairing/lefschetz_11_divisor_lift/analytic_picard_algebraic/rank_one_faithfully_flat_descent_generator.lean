module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Rank-one descent along a faithfully flat local algebra: if `B ⊗[R] M` is
`B`-linearly isomorphic to `B`, then some `m : M` generates `M` freely, i.e.
the `R`-linear map `r ↦ r • m` is bijective. -/
@[blueprint "rank_one_faithfully_flat_descent_generator"]
theorem exists_bijective_toSpanSingleton_of_faithfullyFlat
    {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
    [IsLocalRing B] [Module.FaithfullyFlat R B]
    {M : Type*} [AddCommGroup M] [Module R M]
    (e : TensorProduct R B M ≃ₗ[B] B) :
    ∃ m : M, Function.Bijective (LinearMap.toSpanSingleton R M m) := by
  obtain ⟨m, hm⟩ : ∃ m : M, IsUnit (e (1 ⊗ₜ[R] m)) := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hmem : ∀ x : M, e (1 ⊗ₜ[R] x) ∈ IsLocalRing.maximalIdeal B := fun x =>
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon x))
    have key : ∀ v : TensorProduct R B M, e v ∈ IsLocalRing.maximalIdeal B := by
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul b x =>
        rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
        exact Submodule.smul_mem _ _ (hmem x)
      | add v w hv hw =>
        rw [map_add]
        exact Submodule.add_mem _ hv hw
    have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
      simpa using key (e.symm 1)
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h1) isUnit_one
  have hcomp : ∀ v : TensorProduct R B R,
      e (((LinearMap.toSpanSingleton R M m).lTensor B) v) =
        (TensorProduct.rid R B) v * e (1 ⊗ₜ[R] m) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul b r =>
      rw [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
        ← TensorProduct.smul_tmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul,
        TensorProduct.rid_tmul, smul_eq_mul]
    | add v w hv hw =>
      rw [map_add, map_add, hv, hw, map_add, add_mul]
  obtain ⟨u, hu⟩ := hm
  have hmul : Function.Bijective (fun s : B => s * (u : B)) := by
    refine ⟨fun a b hab => ?_, fun c => ⟨c * (↑u⁻¹ : B), ?_⟩⟩
    · simpa using congrArg (fun t : B => t * (↑u⁻¹ : B)) hab
    · simp [mul_assoc]
  have hcompBij : Function.Bijective
      (⇑e ∘ ⇑((LinearMap.toSpanSingleton R M m).lTensor B)) := by
    have hfun : ⇑e ∘ ⇑((LinearMap.toSpanSingleton R M m).lTensor B) =
        (fun s : B => s * (u : B)) ∘ ⇑(TensorProduct.rid R B) := by
      funext v
      simpa [hu] using hcomp v
    rw [hfun]
    exact hmul.comp (TensorProduct.rid R B).bijective
  have hlTensor : Function.Bijective
      ((LinearMap.toSpanSingleton R M m).lTensor B) :=
    (Function.Bijective.of_comp_iff' e.bijective _).mp hcompBij
  exact ⟨m, (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R B _).mp hlTensor⟩

end HodgeAtoms
