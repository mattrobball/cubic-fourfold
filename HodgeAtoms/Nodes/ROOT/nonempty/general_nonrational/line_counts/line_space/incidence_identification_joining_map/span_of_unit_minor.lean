module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Grassmannian.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.StdBasis

public section

open TensorProduct

namespace HodgeAtoms

/-- Over a field `𝕜`, if one `2×2` minor of two coordinate families is a unit, those families determine two
vectors that span a direct summand of `A ⊗ V` whose quotient is free of rank `finrank V - 2`. -/
@[blueprint "joining_span_of_unit_minor"]
theorem joining_span_of_unit_minor
    {𝕜 : Type} [Field 𝕜] {V : Type} [AddCommGroup V] [Module 𝕜 V]
    (hV : Module.finrank 𝕜 V = 6)
    (b : Module.Basis (Fin 6) 𝕜 V)
    {A : Type} [CommRing A] [Algebra 𝕜 A]
    (x y : Fin 6 → A)
    (i j : Fin 6) (hij : i ≠ j)
    (hunit : IsUnit (x i * y j - x j * y i)) :
    ∃ N : Module.Grassmannian A (A ⊗[𝕜] V) (Module.finrank 𝕜 V - 2),
      N.toSubmodule =
        Submodule.span A
          ({∑ k, x k ⊗ₜ[𝕜] b k, ∑ k, y k ⊗ₜ[𝕜] b k} : Set (A ⊗[𝕜] V)) := by
  classical
  let v : A ⊗[𝕜] V := ∑ k, x k ⊗ₜ[𝕜] b k
  let w : A ⊗[𝕜] V := ∑ k, y k ⊗ₜ[𝕜] b k
  let bA : Module.Basis (Fin 6) A (A ⊗[𝕜] V) := b.baseChange A
  let Δ : A := x i * y j - x j * y i
  let Δinv : A := ↑(hunit.unit)⁻¹
  have hΔ : Δinv * Δ = 1 := by
    simp [Δinv, Δ]
  have hcoord_v (k : Fin 6) : bA.coord k v = x k := by
    simp only [v, bA, map_sum, Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul,
      Module.Basis.repr_self_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcoord_w (k : Fin 6) : bA.coord k w = y k := by
    simp only [w, bA, map_sum, Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul,
      Module.Basis.repr_self_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let aCoeff : (A ⊗[𝕜] V) →ₗ[A] A :=
    Δinv • ((y j • bA.coord i) - (y i • bA.coord j))
  let cCoeff : (A ⊗[𝕜] V) →ₗ[A] A :=
    Δinv • ((x i • bA.coord j) - (x j • bA.coord i))
  have ha_v : aCoeff v = 1 := by
    simp only [aCoeff, LinearMap.smul_apply, LinearMap.sub_apply, hcoord_v, smul_eq_mul]
    rw [show y j * x i - y i * x j = Δ by simp [Δ, mul_comm], hΔ]
  have hc_v : cCoeff v = 0 := by
    simp only [cCoeff, LinearMap.smul_apply, LinearMap.sub_apply, hcoord_v, smul_eq_mul]
    ring
  have ha_w : aCoeff w = 0 := by
    simp only [aCoeff, LinearMap.smul_apply, LinearMap.sub_apply, hcoord_w, smul_eq_mul]
    ring
  have hc_w : cCoeff w = 1 := by
    simp only [cCoeff, LinearMap.smul_apply, LinearMap.sub_apply, hcoord_w, smul_eq_mul]
    rw [show x i * y j - x j * y i = Δ by rfl, hΔ]
  let rem : (A ⊗[𝕜] V) →ₗ[A] (A ⊗[𝕜] V) :=
    LinearMap.id - aCoeff.smulRight v - cCoeff.smulRight w
  have hrem_coord (z : A ⊗[𝕜] V) (k : Fin 6) :
      bA.coord k (rem z) = bA.coord k z - aCoeff z * x k - cCoeff z * y k := by
    simp only [rem, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul, hcoord_v, hcoord_w, smul_eq_mul]
  have hrem_i (z : A ⊗[𝕜] V) : bA.coord i (rem z) = 0 := by
    rw [hrem_coord, sub_sub, sub_eq_zero]
    simp only [aCoeff, cCoeff, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [eq_comm]
    have hmul : Δinv * Δ * bA.coord i z = bA.coord i z := by rw [hΔ, one_mul]
    calc
      Δinv * (y j * bA.coord i z - y i * bA.coord j z) * x i +
          Δinv * (x i * bA.coord j z - x j * bA.coord i z) * y i
        = Δinv * (bA.coord i z * Δ) := by ring
      _ = Δinv * Δ * bA.coord i z := by ring
      _ = bA.coord i z := hmul
  have hrem_j (z : A ⊗[𝕜] V) : bA.coord j (rem z) = 0 := by
    rw [hrem_coord, sub_sub, sub_eq_zero]
    simp only [aCoeff, cCoeff, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [eq_comm]
    have hmul : Δinv * Δ * bA.coord j z = bA.coord j z := by rw [hΔ, one_mul]
    calc
      Δinv * (y j * bA.coord i z - y i * bA.coord j z) * x j +
          Δinv * (x i * bA.coord j z - x j * bA.coord i z) * y j
        = Δinv * (bA.coord j z * Δ) := by ring
      _ = Δinv * Δ * bA.coord j z := by ring
      _ = bA.coord j z := hmul
  let ι := {k : Fin 6 // k ≠ i ∧ k ≠ j}
  let φ : (A ⊗[𝕜] V) →ₗ[A] (ι → A) :=
    LinearMap.pi fun k : ι => bA.coord k.1 ∘ₗ rem
  have hker : LinearMap.ker φ = Submodule.span A {v, w} := by
    apply le_antisymm
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hrem0 : rem z = 0 := by
        refine (bA.forall_coord_eq_zero_iff).1 ?_
        intro k
        by_cases hi : k = i
        · simp [hi, hrem_i]
        · by_cases hj : k = j
          · simp [hj, hrem_j]
          · have hk : k ≠ i ∧ k ≠ j := ⟨hi, hj⟩
            have hφ : φ z ⟨k, hk⟩ = 0 := congrFun hz ⟨k, hk⟩
            simpa [φ, LinearMap.pi_apply] using hφ
      have hz' : z = aCoeff z • v + cCoeff z • w := by
        have : z - aCoeff z • v - cCoeff z • w = 0 := by
          simpa [rem, LinearMap.sub_apply, LinearMap.smulRight_apply] using hrem0
        rw [sub_sub, sub_eq_zero] at this
        exact this
      rw [hz']
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        ext k
        simp [φ, LinearMap.pi_apply, LinearMap.comp_apply, rem, ha_v, hc_v,
          LinearMap.smulRight_apply]
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        ext k
        simp [φ, LinearMap.pi_apply, LinearMap.comp_apply, rem, ha_w, hc_w,
          LinearMap.smulRight_apply]
  have hcoord_basis (t k : Fin 6) : bA.coord t (bA k) = if k = t then 1 else 0 := by
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  have hsurj : Function.Surjective φ := by
    intro f
    let z : A ⊗[𝕜] V := ∑ k : ι, f k • bA k.1
    have hcoord_z (t : Fin 6) :
        bA.coord t z = ∑ k : ι, f k * (if k.1 = t then (1 : A) else 0) := by
      simp only [z, map_sum, map_smul, smul_eq_mul, hcoord_basis]
    have hi0 : bA.coord i z = 0 := by
      rw [hcoord_z]
      refine Finset.sum_eq_zero ?_
      intro k _
      simp [k.2.1]
    have hj0 : bA.coord j z = 0 := by
      rw [hcoord_z]
      refine Finset.sum_eq_zero ?_
      intro k _
      simp [k.2.2]
    have hk0 (k : ι) : bA.coord k.1 z = f k := by
      rw [hcoord_z, Finset.sum_eq_single k]
      · simp
      · intro k' _ hne
        have : k'.1 ≠ k.1 := fun h => hne (Subtype.ext h)
        simp [this]
      · intro hk
        cases hk (Finset.mem_univ _)
    have ha0 : aCoeff z = 0 := by
      simp only [aCoeff, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hi0, hj0]
      ring
    have hc0 : cCoeff z = 0 := by
      simp only [cCoeff, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hi0, hj0]
      ring
    refine ⟨z, ?_⟩
    ext k
    rw [LinearMap.pi_apply, LinearMap.comp_apply, hrem_coord, ha0, hc0, zero_mul, zero_mul,
      sub_zero, sub_zero, hk0]
  have hcard : Fintype.card ι = 4 := by
    rw [Fintype.card_subtype]
    have hpair : ({i, j} : Finset (Fin 6)).card = 2 := Finset.card_pair hij
    have hcompl : (({i, j} : Finset (Fin 6))ᶜ).card = 4 := by
      rw [Finset.card_compl, hpair, Fintype.card_fin]
    have hEq : Finset.univ.filter (fun k : Fin 6 => k ≠ i ∧ k ≠ j) =
        ({i, j} : Finset (Fin 6))ᶜ := by
      ext k
      simp
    simpa [hEq] using hcompl
  have hrank : ∀ p, Module.rankAtStalk (R := A) (ι → A) p = Module.finrank 𝕜 V - 2 := by
    intro p
    have : Nontrivial A := by
      refine ⟨0, 1, ?_⟩
      intro h
      have hone : (1 : A) ∈ p.asIdeal := by simpa [h] using Ideal.zero_mem p.asIdeal
      exact Ideal.IsPrime.ne_top p.isPrime (Ideal.eq_top_of_isUnit_mem p.asIdeal hone isUnit_one)
    rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A) (M := ι → A)) p,
      Module.finrank_eq_card_basis (Pi.basisFun A ι), hcard, hV]
    norm_num
  refine ⟨Module.Grassmannian.ofSurjective φ hsurj hrank, ?_⟩
  simpa [Module.Grassmannian.toSubmodule_ofSurjective] using hker

end HodgeAtoms
