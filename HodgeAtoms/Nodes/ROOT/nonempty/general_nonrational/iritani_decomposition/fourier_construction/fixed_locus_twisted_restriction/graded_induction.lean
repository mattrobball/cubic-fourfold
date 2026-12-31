module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

public section
open scoped TensorProduct
open Ideal.AssociatedGraded
namespace HodgeAtoms

variable {k A B T : Type} [Field k] [CommRing A] [CommRing B] [CommRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]

/-- A power of the sum of the two extended ideals is additively generated
by pure tensors of the corresponding total filtration degree. -/
theorem bigJFixed_graded_induction
    (I : Ideal A) (J : Ideal B)
    (L : Ideal (A ⊗[k] B))
    (eq : L = I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom ⊔
      J.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom)
    (n : ℕ) (P : A ⊗[k] B → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (pure : ∀ i j, i+j = n → ∀ (x : ↥(I^i)) (y : ↥(J^j)), P (x.val ⊗ₜ[k] y.val)) :
    ∀ z ∈ L^n, P z := by
  revert P zero add pure
  induction n with
  | zero =>
      intro P zero add pure z _
      exact TensorProduct.inductionOn z
        (fun x y => pure 0 0 rfl ⟨x, Ideal.mem_pow_zero _ _⟩ ⟨y, Ideal.mem_pow_zero _ _⟩)
        (fun x y hx hy => add x y hx hy)
  | succ n ih =>
      intro P zero add pure
      have left_key : ∀ y ∈ I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom,
          ∀ m ∈ L ^ n, P (m * y) := by
        intro y hy
        have hy' : y ∈ Submodule.span (A ⊗[k] B)
            (⇑(Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom '' ↑I) := hy
        clear hy
        induction hy' using Submodule.span_induction with
        | mem w hw =>
            obtain ⟨a, haI, rfl⟩ := hw
            intro m hm
            refine ih (fun z => P (z * (a ⊗ₜ[k] (1 : B)))) ?_ ?_ ?_ m hm
            · simpa using zero
            · intro x y hx hy
              rw [add_mul]
              exact add _ _ hx hy
            · intro i j hij x y
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              have ha1 : a ∈ I ^ 1 := by rwa [pow_one]
              have hx' : x.val * a ∈ I ^ (i + 1) :=
                Ideal.mul_mem_pow_add x.property ha1
              exact pure (i + 1) j (by omega) ⟨x.val * a, hx'⟩ y
        | zero =>
            intro m _
            simpa using zero
        | add x y _ _ hx hy =>
            intro m hm
            rw [mul_add]
            exact add _ _ (hx m hm) (hy m hm)
        | smul c x _ hx =>
            intro m hm
            have hmc : m * c ∈ L ^ n := Ideal.mul_mem_right c _ hm
            have h := hx (m * c) hmc
            rwa [smul_eq_mul, ← mul_assoc]
      have right_key : ∀ y ∈ J.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom,
          ∀ m ∈ L ^ n, P (m * y) := by
        intro y hy
        have hy' : y ∈ Submodule.span (A ⊗[k] B)
            (⇑(Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom '' ↑J) := hy
        clear hy
        induction hy' using Submodule.span_induction with
        | mem w hw =>
            obtain ⟨b, hbJ, rfl⟩ := hw
            intro m hm
            refine ih (fun z => P (z * ((1 : A) ⊗ₜ[k] b))) ?_ ?_ ?_ m hm
            · simpa using zero
            · intro x y hx hy
              rw [add_mul]
              exact add _ _ hx hy
            · intro i j hij x y
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              have hb1 : b ∈ J ^ 1 := by rwa [pow_one]
              have hy' : y.val * b ∈ J ^ (j + 1) :=
                Ideal.mul_mem_pow_add y.property hb1
              exact pure i (j + 1) (by omega) x ⟨y.val * b, hy'⟩
        | zero =>
            intro m _
            simpa using zero
        | add x y _ _ hx hy =>
            intro m hm
            rw [mul_add]
            exact add _ _ (hx m hm) (hy m hm)
        | smul c x _ hx =>
            intro m hm
            have hmc : m * c ∈ L ^ n := Ideal.mul_mem_right c _ hm
            have h := hx (m * c) hmc
            rwa [smul_eq_mul, ← mul_assoc]
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro m hm l hl
        rw [eq] at hl
        obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp hl
        have hml : m * l = m * y + m * w := by rw [← hyw, mul_add]
        rw [hml]
        exact add _ _ (left_key y hy m hm) (right_key w hw m hm)
      · intro x y hx hy
        exact add x y hx hy

end HodgeAtoms
