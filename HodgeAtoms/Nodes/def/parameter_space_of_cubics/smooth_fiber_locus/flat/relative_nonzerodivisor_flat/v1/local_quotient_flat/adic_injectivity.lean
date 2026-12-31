module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity.layer_equiv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-! Injectivity of multiplication modulo powers of an extended maximal ideal. -/

public section

open scoped TensorProduct

/-- For a flat algebra over a local ring, injectivity of multiplication modulo
the extended maximal ideal lifts to every positive power of that ideal. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity"]
theorem Ideal.Quotient.mul_injective_pow_map_maximalIdeal_of_flat
    {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    (φ : A →+* B) (hflat : letI := φ.toAlgebra; Module.Flat A B) (t : B) :
    let J := Ideal.map φ (IsLocalRing.maximalIdeal A)
    Function.Injective (fun x : B ⧸ J => Ideal.Quotient.mk J t * x) →
      ∀ n : ℕ, 1 ≤ n →
        Function.Injective (fun x : B ⧸ J ^ n => Ideal.Quotient.mk (J ^ n) t * x) := by
  let := φ.toAlgebra
  let : Module.Flat A B := hflat
  dsimp only
  let J := Ideal.map φ (IsLocalRing.maximalIdeal A)
  change Function.Injective (fun x : B ⧸ J => Ideal.Quotient.mk J t * x) →
    ∀ n : ℕ, 1 ≤ n →
      Function.Injective (fun x : B ⧸ J ^ n => Ideal.Quotient.mk (J ^ n) t * x)
  intro ht
  have hgraded : ∀ n : ℕ, 1 ≤ n → ∀ x : B,
      x ∈ J ^ n → t * x ∈ J ^ (n + 1) → x ∈ J ^ (n + 1) := by
    intro n hn x hx htx
    let m := IsLocalRing.maximalIdeal A
    let V := (m ^ n : Ideal A) ⧸
      Submodule.comap (m ^ n).subtype (m ^ (n + 1))
    let Q := (J ^ n : Ideal B) ⧸
      Submodule.comap (J ^ n).subtype (J ^ (n + 1))
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    let : Algebra (A ⧸ m) (B ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    obtain ⟨s, hs⟩ := HodgeAtoms.exists_flatAdicLayerEquiv φ hflat n hn
    let : Module (A ⧸ m) V := s
    obtain ⟨e, _⟩ := hs.2
    let f : (B ⧸ J) →ₗ[A ⧸ m] (B ⧸ J) :=
      LinearMap.mul (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk J t)
    have hf : Function.Injective f := ht
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := V) f hf
    have hmul (z : (B ⧸ J) ⊗[A ⧸ m] V) : f.rTensor V z = t • z := by
      induction z using TensorProduct.induction_on with
      | zero =>
          rw [map_zero]
          exact (TensorProduct.smul_zero t).symm
      | tmul b v =>
          rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
          congr 1
      | add z w hz hw =>
          rw [map_add, hz, hw]
          exact (smul_add t z w).symm
    have hQ : Function.Injective (fun z : Q => t • z) := by
      intro z w h
      apply e.symm.injective
      apply hinj
      rw [hmul, hmul]
      exact (e.symm.map_smul t z).symm.trans
        ((congrArg e.symm h).trans (e.symm.map_smul t w))
    have hz : (Submodule.Quotient.mk (⟨x, hx⟩ : (J ^ n : Ideal B)) : Q) = 0 := by
      apply hQ
      change t • (Submodule.Quotient.mk (⟨x, hx⟩ : (J ^ n : Ideal B)) : Q) = t • (0 : Q)
      rw [smul_zero, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr htx
    exact (Submodule.Quotient.mk_eq_zero
      (Submodule.comap (J ^ n).subtype (J ^ (n + 1)))).mp hz
  have hmem : ∀ n : ℕ, 1 ≤ n → ∀ x : B, t * x ∈ J ^ n → x ∈ J ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        intro x hx
        have hx' : Ideal.Quotient.mk J (t * x) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [pow_one] using hx)
        have hzero : Ideal.Quotient.mk J x = 0 := by
          apply ht
          simpa only [map_mul, mul_zero] using hx'
        simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hzero
    | succ n hn ih =>
        intro x hx
        exact hgraded n hn x (ih x (Ideal.pow_le_pow_right (Nat.le_succ n) hx)) hx
  intro n hn x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mpr
  apply hmem n hn
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_mul, map_sub, mul_sub, sub_eq_zero] using hxy
