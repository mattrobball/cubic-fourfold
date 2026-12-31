module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change and the degree zero part of a graded ring

If a graded ring `C` is the base change of a graded ring `N` along a map of rings of degree zero,
then the degree zero part of `C` is the base change of the degree zero part of `N`.
-/

public section

open TensorProduct

universe u

namespace HodgeAtoms

/-- A ring homomorphism that preserves degrees commutes with the projections to the homogeneous
parts. -/
private theorem decompose_map_eq {N₀ N C₀ C : Type*} [CommRing N₀] [CommRing N] [CommRing C₀]
    [CommRing C] [Algebra N₀ N] [Algebra C₀ C] (𝒩 : ℤ → Submodule N₀ N) [GradedRing 𝒩]
    (𝒞 : ℤ → Submodule C₀ C) [GradedRing 𝒞] (f : N →+* C) (hf : ∀ d, ∀ x ∈ 𝒩 d, f x ∈ 𝒞 d) (x : N)
    (d : ℤ) : (DirectSum.decompose 𝒞 (f x) d : C) = f (DirectSum.decompose 𝒩 x d) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒩 with
  | zero => simp
  | @homogeneous i m =>
    by_cases h : i = d
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒞 (hf _ _ m.2), DirectSum.decompose_of_mem_same 𝒩 m.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒞 (hf _ _ m.2) h, DirectSum.decompose_of_mem_ne 𝒩 m.2 h,
        map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
      DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]

/-- The projection of a graded ring to its degree zero part, as a map to a ring identified with
that part. -/
private theorem exists_projection {R₀ N₀ N : Type*} [CommRing R₀] [CommRing N₀] [CommRing N]
    [Algebra R₀ N₀] [Algebra N₀ N] [Algebra R₀ N] [IsScalarTower R₀ N₀ N]
    (𝒩 : ℤ → Submodule N₀ N) [GradedRing 𝒩] (hinj : Function.Injective (algebraMap N₀ N))
    (h𝒩 : ∀ x, x ∈ 𝒩 0 ↔ ∃ r, algebraMap N₀ N r = x) :
    ∃ p : N →ₗ[R₀] N₀, (∀ x, algebraMap N₀ N (p x) = DirectSum.decompose 𝒩 x 0) ∧
      ∀ r, p (algebraMap N₀ N r) = r := by
  choose p hp using fun x : N => (h𝒩 _).mp (DirectSum.decompose 𝒩 x 0).2
  refine ⟨{ toFun := p, map_add' := fun x y => hinj ?_, map_smul' := fun r x => hinj ?_ }, hp,
    fun r => hinj ?_⟩
  · rw [map_add, hp, hp, hp, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  · have h1 : r • x = algebraMap R₀ N₀ r • x := (algebraMap_smul N₀ r x).symm
    rw [RingHom.id_apply, hp, h1, DirectSum.decompose_smul, DirectSum.smul_apply,
      Submodule.coe_smul, Algebra.smul_def r (p x), map_mul, hp, Algebra.smul_def]
  · exact (hp _).trans (DirectSum.decompose_of_mem_same 𝒩 ((h𝒩 _).mpr ⟨r, rfl⟩))

/-- Let `N` and `C` be `ℤ`-graded rings with degree zero parts `N₀` and `C₀`, let `N → C` be a
homomorphism that preserves degrees, and let `A₀` be a ring over `R₀` with maps `R₀ → N₀` and
`A₀ → C₀`. If `C = A₀ ⊗ N` over `R₀`, then `C₀ = A₀ ⊗ N₀` over `R₀`. -/
theorem productMap_bijective_degree_zero {R₀ A₀ N₀ N C₀ C : Type u} [CommRing R₀] [CommRing A₀]
    [CommRing N₀] [CommRing N] [CommRing C₀] [CommRing C]
    [Algebra R₀ A₀] [Algebra R₀ N₀] [Algebra R₀ N] [Algebra R₀ C₀] [Algebra R₀ C]
    [Algebra N₀ N] [Algebra C₀ C] [Algebra A₀ C₀] [Algebra A₀ C] [Algebra N₀ C₀] [Algebra N C]
    [IsScalarTower R₀ N₀ N] [IsScalarTower R₀ A₀ C₀] [IsScalarTower R₀ N₀ C₀]
    [IsScalarTower R₀ A₀ C] [IsScalarTower R₀ N C] [IsScalarTower A₀ C₀ C]
    [IsScalarTower R₀ C₀ C]
    (hcomm : ∀ x : N₀, algebraMap N C (algebraMap N₀ N x) = algebraMap C₀ C (algebraMap N₀ C₀ x))
    (𝒩 : ℤ → Submodule N₀ N) [GradedRing 𝒩] (hNinj : Function.Injective (algebraMap N₀ N))
    (h𝒩 : ∀ x, x ∈ 𝒩 0 ↔ ∃ r, algebraMap N₀ N r = x)
    (𝒞 : ℤ → Submodule C₀ C) [GradedRing 𝒞] (hCinj : Function.Injective (algebraMap C₀ C))
    (h𝒞 : ∀ x, x ∈ 𝒞 0 ↔ ∃ r, algebraMap C₀ C r = x)
    (hdeg : ∀ d, ∀ x ∈ 𝒩 d, algebraMap N C x ∈ 𝒞 d)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R₀ A₀ C) (IsScalarTower.toAlgHom R₀ N C))) :
    Function.Bijective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R₀ A₀ C₀) (IsScalarTower.toAlgHom R₀ N₀ C₀)) := by
  let β := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R₀ A₀ C)
    (IsScalarTower.toAlgHom R₀ N C)
  let β₀ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R₀ A₀ C₀)
    (IsScalarTower.toAlgHom R₀ N₀ C₀)
  have hβ : ∀ a n, β (a ⊗ₜ n) = algebraMap A₀ C a * algebraMap N C n := fun a n =>
    Algebra.TensorProduct.productMap_apply_tmul _ _ a n
  have hβ₀ : ∀ a n, β₀ (a ⊗ₜ n) = algebraMap A₀ C₀ a * algebraMap N₀ C₀ n := fun a n =>
    Algebra.TensorProduct.productMap_apply_tmul _ _ a n
  obtain ⟨p, hp, hp'⟩ := exists_projection (R₀ := R₀) 𝒩 hNinj h𝒩
  obtain ⟨r, hr, hr'⟩ := exists_projection (R₀ := R₀) 𝒞 hCinj h𝒞
  let i : N₀ →ₗ[R₀] N := (IsScalarTower.toAlgHom R₀ N₀ N).toLinearMap
  have h1 : ∀ t : A₀ ⊗[R₀] N₀, β (i.lTensor A₀ t) = algebraMap C₀ C (β₀ t) := by
    intro t
    induction t with
    | tmul a x =>
      rw [LinearMap.lTensor_tmul, hβ, hβ₀, map_mul, ← hcomm, ← IsScalarTower.algebraMap_apply]
      rfl
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  have h2 : ∀ t : A₀ ⊗[R₀] N, β₀ (p.lTensor A₀ t) = r (β t) := by
    intro t
    induction t with
    | tmul a x =>
      apply hCinj
      rw [LinearMap.lTensor_tmul, hr, hβ, hβ₀, map_mul, ← hcomm, hp,
        ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A₀ C₀ C,
        ← Algebra.smul_def, ← Algebra.smul_def, DirectSum.decompose_smul, DirectSum.smul_apply,
        Submodule.coe_smul, decompose_map_eq 𝒩 𝒞 (algebraMap N C) hdeg]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  have h3 : ∀ t : A₀ ⊗[R₀] N₀, p.lTensor A₀ (i.lTensor A₀ t) = t := by
    intro t
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : p ∘ₗ i = LinearMap.id := LinearMap.ext hp'
    rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    have h4 : i.lTensor A₀ t = 0 := hbij.1 (by
      change β _ = β 0
      rw [h1, map_zero, show β₀ t = 0 from ht, map_zero])
    rw [← h3 t, h4, map_zero]
  · intro c
    obtain ⟨t, ht⟩ := hbij.2 (algebraMap C₀ C c)
    exact ⟨p.lTensor A₀ t, (h2 t).trans ((congrArg r ht).trans (hr' c))⟩

end HodgeAtoms
