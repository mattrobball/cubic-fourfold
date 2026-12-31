module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Flat.Basic

/-!
# The value of the pole function when the node coefficient is not a unit

Let `A → A'` be flat, let `φ₀ : IA' → A'`, and suppose the extension of `ψ : I → A` to `A'` is
`l φ₀ + m ι` with `l = j + t`, `j ∈ IA'`, `t ∈ JA'`. If `h` in an `A`-algebra `Λ` satisfies
`f h = ψ f` for `f ∈ I`, then the image of `h - m'` (with `m' = m + φ₀ j`) in `Λ ⊗ A'` lies in every
prime `Q'` which has a prime `z` of `Λ` below it, with `JΛ ⊆ z` and `z ⊉ I`.
-/

public section

namespace HodgeAtoms

open TensorProduct

/-- Going down along a flat base change moves the relation `f (h - m') = t φ₀ f` to the point
below. -/
@[blueprint "HodgeAtoms.sub_mem_of_not_unit_coefficient"]
theorem sub_mem_of_not_unit_coefficient {A A' Λ : Type*} [CommRing A] [CommRing A'] [CommRing Λ]
    [Algebra A A'] [Algebra A Λ] [Module.Flat A A'] (I J : Ideal A)
    (φ₀ : I.map (algebraMap A A') →ₗ[A'] A') (ψ : I →ₗ[A] A) (l m j t : A')
    (e : ∀ f : I, algebraMap A A' (ψ f) =
      l * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap A A' f)
    (hj : j ∈ I.map (algebraMap A A')) (ht : t ∈ J.map (algebraMap A A')) (hlj : l = j + t)
    (h : Λ) (hh : ∀ f : I, algebraMap A Λ f * h = algebraMap A Λ (ψ f))
    (z : Ideal Λ) [z.IsPrime] (hJz : J.map (algebraMap A Λ) ≤ z) (f₀ : I)
    (hf₀ : algebraMap A Λ f₀ ∉ z)
    (Q' : Ideal (Λ ⊗[A] A')) [Q'.IsPrime]
    (hzQ : z ≤ Q'.comap (Algebra.TensorProduct.includeLeft : Λ →ₐ[A] Λ ⊗[A] A')) :
    h ⊗ₜ[A] 1 - 1 ⊗ₜ[A] (m + φ₀ ⟨j, hj⟩) ∈ Q' := by
  haveI : Module.Flat Λ (Λ ⊗[A] A') := inferInstance
  haveI : Algebra.HasGoingDown Λ (Λ ⊗[A] A') := inferInstance
  have hzQ' : z ≤ Q'.under Λ := hzQ
  obtain ⟨P, hPQ, hPprime, hPlies⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (R := Λ) (S := Λ ⊗[A] A') (p := z) (q := Q'.under Λ) Q' hzQ'
  have hPz : ∀ x : Λ, (x ⊗ₜ[A] (1 : A')) ∈ P ↔ x ∈ z := fun x => by
    have := hPlies.over
    rw [Ideal.under_def] at this
    rw [this]
    rfl
  refine hPQ ?_
  have hf₀P : (algebraMap A Λ f₀) ⊗ₜ[A] (1 : A') ∉ P := fun hmem => hf₀ ((hPz _).mp hmem)
  -- the element `t` is in `P`
  have htP : (1 : Λ) ⊗ₜ[A] t ∈ P := by
    have h1 : J.map (algebraMap A A') ≤ P.comap
        (Algebra.TensorProduct.includeRight : A' →ₐ[A] Λ ⊗[A] A').toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h2 : algebraMap A Λ a ∈ z := hJz (Ideal.mem_map_of_mem _ ha)
      have h3 : (algebraMap A Λ a) ⊗ₜ[A] (1 : A') ∈ P := (hPz _).mpr h2
      have h4 : (algebraMap A Λ a) ⊗ₜ[A] (1 : A') =
          (1 : Λ) ⊗ₜ[A] (algebraMap A A' a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
      rw [Ideal.mem_comap]
      change (1 : Λ) ⊗ₜ[A] (algebraMap A A' a) ∈ P
      rw [← h4]
      exact h3
    exact h1 ht
  -- absorbing `j`
  have hjφ : ∀ f : I, j * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ =
      φ₀ ⟨j, hj⟩ * algebraMap A A' f := by
    intro f
    have h1 : j • (⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ : I.map (algebraMap A A')) =
        algebraMap A A' f • (⟨j, hj⟩ : I.map (algebraMap A A')) :=
      Subtype.ext (mul_comm _ _)
    have h2 := congrArg φ₀ h1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    exact h2.trans (mul_comm _ _)
  have key : ((algebraMap A Λ f₀) ⊗ₜ[A] (1 : A')) *
      (h ⊗ₜ[A] 1 - 1 ⊗ₜ[A] (m + φ₀ ⟨j, hj⟩)) = (1 : Λ) ⊗ₜ[A] (t * φ₀ ⟨algebraMap A A' f₀,
        Ideal.mem_map_of_mem _ f₀.2⟩) := by
    have h1 : (algebraMap A Λ f₀) ⊗ₜ[A] (1 : A') * (h ⊗ₜ[A] (1 : A')) =
        (1 : Λ) ⊗ₜ[A] algebraMap A A' (ψ f₀) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hh f₀, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one (A := A'), smul_tmul]
    have h2 : (algebraMap A Λ f₀) ⊗ₜ[A] (1 : A') =
        (1 : Λ) ⊗ₜ[A] (algebraMap A A' f₀) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
    rw [mul_sub, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_sub, e f₀,
      hlj]
    congr 1
    have := hjφ f₀
    linear_combination this
  have hprod : (1 : Λ) ⊗ₜ[A] (t * φ₀ ⟨algebraMap A A' f₀, Ideal.mem_map_of_mem _ f₀.2⟩) ∈ P := by
    have : (1 : Λ) ⊗ₜ[A] (t * φ₀ ⟨algebraMap A A' f₀, Ideal.mem_map_of_mem _ f₀.2⟩) =
        ((1 : Λ) ⊗ₜ[A] t) * ((1 : Λ) ⊗ₜ[A] φ₀ ⟨algebraMap A A' f₀, Ideal.mem_map_of_mem _ f₀.2⟩) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [this]
    exact P.mul_mem_right _ htP
  rw [← key] at hprod
  exact (Ideal.IsPrime.mem_or_mem hPprime hprod).resolve_left hf₀P

end HodgeAtoms
