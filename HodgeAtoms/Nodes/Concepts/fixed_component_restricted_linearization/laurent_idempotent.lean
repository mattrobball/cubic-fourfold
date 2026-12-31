module

public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- An idempotent element of the Laurent monoid algebra whose augmentation is `1` is `1`.
The proof passes to the quotient by each prime ideal: in a domain, an idempotent is `0` or `1`,
and augmentation `1` rules out `0`.  Hence all coefficients of `1 - e` lie in every prime ideal,
so they are nilpotent; then `1 - e` is a nilpotent idempotent, hence zero. -/
theorem eq_one_of_idempotent_of_augmentation {A : Type u} [CommRing A] {r : ℕ}
    (e : MonoidAlgebra A (Multiplicative (Fin r →₀ ℤ))) (he : IsIdempotentElem e)
    (h1 : MonoidAlgebra.augmentation A (Multiplicative (Fin r →₀ ℤ)) e = 1) :
    e = 1 := by
  classical
  let Λ := Multiplicative (Fin r →₀ ℤ)
  let f : MonoidAlgebra A Λ := 1 - e
  have hf_idem : IsIdempotentElem f := by
    change f * f = f
    have he' : e * e = e := he
    dsimp only [f]
    rw [show (1 - e) * (1 - e) = 1 - e - e + e * e by ring, he']
    ring
  have hf_coeff : ∀ m : Λ, IsNilpotent (f.coeff m) := by
    intro m
    rw [nilpotent_iff_mem_prime]
    intro p hp
    let K := A ⧸ p
    let φ : A →+* K := Ideal.Quotient.mk p
    let φM : MonoidAlgebra A Λ →+* MonoidAlgebra K Λ :=
      MonoidAlgebra.mapRingHom Λ φ
    have hφe_idem : IsIdempotentElem (φM e) := he.map φM
    have hφe_aug : MonoidAlgebra.augmentation K Λ (φM e) = 1 := by
      have hmap : MonoidAlgebra.augmentation K Λ (MonoidAlgebra.mapRingHom Λ φ e) =
          φ (MonoidAlgebra.augmentation A Λ e) :=
        MonoidAlgebra.augmentation_mapRingHom A φ e
      change MonoidAlgebra.augmentation K Λ (φM e) = 1
      rw [show φM e = MonoidAlgebra.mapRingHom Λ φ e from rfl, hmap, h1, map_one]
    have hφe_ne_zero : φM e ≠ 0 := by
      intro h
      rw [h] at hφe_aug
      simp at hφe_aug
    have hφe_or : φM e = 0 ∨ φM e = 1 := by
      have hmul : φM e * (φM e - 1) = 0 := by
        have h : φM e * φM e = φM e := hφe_idem
        rw [mul_sub, mul_one, h, sub_self]
      rcases mul_eq_zero.mp hmul with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1')
    have hφf_zero : φM f = 0 := by
      have hsub : φM f = 1 - φM e := by
        dsimp only [f]
        rw [map_sub, map_one]
      rcases hφe_or with h0 | h1'
      · exact absurd h0 hφe_ne_zero
      · rw [hsub, h1', sub_self]
    have hcoeff : (φM f).coeff m = 0 := by
      rw [hφf_zero]
      simp
    have hcoeff' : φ (f.coeff m) = 0 := by
      simpa [φM] using hcoeff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff'
  have hterm : ∀ m : Λ, IsNilpotent (MonoidAlgebra.single m (f.coeff m)) := by
    intro m
    obtain ⟨n, hn⟩ := hf_coeff m
    refine ⟨n + 1, ?_⟩
    have hpow : ∀ k : ℕ,
        (MonoidAlgebra.single m (f.coeff m) : MonoidAlgebra A Λ) ^ k =
          MonoidAlgebra.single (m ^ k) ((f.coeff m) ^ k) := by
      intro k
      induction k with
      | zero =>
          simp [MonoidAlgebra.one_def]
      | succ k ih =>
          calc
            (MonoidAlgebra.single m (f.coeff m) : MonoidAlgebra A Λ) ^ (k + 1) =
                (MonoidAlgebra.single m (f.coeff m) : MonoidAlgebra A Λ) ^ k *
                  MonoidAlgebra.single m (f.coeff m) := by rw [pow_succ]
            _ = MonoidAlgebra.single (m ^ k) ((f.coeff m) ^ k) *
                  MonoidAlgebra.single m (f.coeff m) := by rw [ih]
            _ = MonoidAlgebra.single (m ^ k * m) ((f.coeff m) ^ k * f.coeff m) :=
                  MonoidAlgebra.single_mul_single _ _ _ _
            _ = MonoidAlgebra.single (m ^ (k + 1)) ((f.coeff m) ^ (k + 1)) := by
                  rw [pow_succ, pow_succ]
    rw [hpow (n + 1), pow_succ, pow_succ, hn, zero_mul]
    simp
  have hf_nil : IsNilpotent f := by
    have hsum : IsNilpotent
        (∑ m ∈ f.coeff.support, MonoidAlgebra.single m (f.coeff m)) :=
      isNilpotent_sum fun m _ => hterm m
    have hfeq : f = ∑ m ∈ f.coeff.support, MonoidAlgebra.single m (f.coeff m) := by
      calc
        f = f.coeff.sum MonoidAlgebra.single :=
            (MonoidAlgebra.sum_coeff_single f).symm
        _ = ∑ m ∈ f.coeff.support, MonoidAlgebra.single m (f.coeff m) := rfl
    rwa [hfeq]
  obtain ⟨n, hn⟩ := hf_nil
  have hzero : f ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  have hpow : ∀ k : ℕ, f ^ (k + 1) = f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          f ^ (k + 1 + 1) = f ^ (k + 1) * f := by rw [pow_succ]
          _ = f * f := by rw [ih]
          _ = f := hf_idem
  have hf0 : f = 0 := by
    rw [← hpow n]
    exact hzero
  have hone : (1 : MonoidAlgebra A Λ) - e = 0 := by
    simpa [f] using hf0
  exact (sub_eq_zero.mp hone).symm

/-- Two `R`-algebra maps from an essentially finite formally unramified `R`-algebra to `R`
agree if they agree after postcomposing with a ring hom `eps : R →+* A` that is injective on
idempotents taking the value `1`. -/
theorem sections_eq_of_unramified {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B]
    (eps : R →+* A) (hR : ∀ e : R, IsIdempotentElem e → eps e = 1 → e = 1)
    (s s' : B →ₐ[R] R) (h : ∀ b : B, eps (s b) = eps (s' b)) : s = s' := by
  classical
  let t := Algebra.FormallyUnramified.elem R B
  let φ : B ⊗[R] B →ₐ[R] R :=
    Algebra.TensorProduct.lift s s' (fun _ _ => Commute.all _ _)
  let e : R := φ t
  have ht_idem : t * t = t := by
    simpa [IsIdempotentElem] using Algebra.FormallyUnramified.isIdempotentElem_elem R B
  have he_idem : IsIdempotentElem e := by
    change e * e = e
    dsimp only [e]
    simpa only [map_mul] using congrArg φ ht_idem
  have hφ_lmul : ∀ z : B ⊗[R] B,
      eps (φ z) = eps (s (Algebra.TensorProduct.lmul' R z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b1 b2 =>
        dsimp only [φ]
        rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
        simp only [map_mul]
        rw [h b2, h b1, ← map_mul, ← map_mul]
    | add x y hx hy =>
        simp only [map_add, hx, hy]
  have he_aug : eps e = 1 := by
    have hφe : eps (φ t) = eps (s (Algebra.TensorProduct.lmul' R t)) := hφ_lmul t
    have hlm : Algebra.TensorProduct.lmul' R t = 1 :=
      Algebra.FormallyUnramified.lmul_elem (R := R) (S := B)
    rw [hlm, map_one, map_one] at hφe
    exact hφe
  have he_one : e = 1 := hR e he_idem he_aug
  ext b
  have hzero : (s' b - s b) * e = 0 := by
    have hann := Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := R) (S := B) b
    have hmap : φ ((1 : B) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : B)) = s' b - s b := by
      rw [map_sub]
      dsimp only [φ]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      simp
    have := congrArg φ hann
    rw [map_mul, hmap, map_zero] at this
    simpa [e] using this
  rw [he_one, mul_one, sub_eq_zero] at hzero
  exact hzero.symm

end HodgeAtoms
