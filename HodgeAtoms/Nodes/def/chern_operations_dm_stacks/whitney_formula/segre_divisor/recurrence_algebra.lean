module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.DirectSum.Module
import TauCeti.LinearAlgebra.End.Basic

public section

namespace HodgeAtoms.Stack

/-- Families of linear maps that shift the degree assemble to a map of direct sums. -/
theorem directSum_exists_shift {A B : ℤ → Type*} [∀ d, AddCommGroup (A d)] [∀ d, Module ℚ (A d)]
    [∀ d, AddCommGroup (B d)] [∀ d, Module ℚ (B d)] (s : ℤ → ℤ)
    (f : ∀ d, A d →ₗ[ℚ] B (s d)) :
    ∃ F : DirectSum ℤ A →ₗ[ℚ] DirectSum ℤ B, ∀ (d : ℤ) (a : A d),
      F (DirectSum.lof ℚ ℤ A d a) = DirectSum.lof ℚ ℤ B (s d) (f d a) :=
  ⟨DirectSum.toModule ℚ ℤ _ fun d => (DirectSum.lof ℚ ℤ B (s d)).comp (f d),
    fun d a => DirectSum.toModule_lof ℚ d a⟩

/-- Two linear maps out of a direct sum that agree on the summands agree. -/
theorem directSum_eq_of_lof {A : ℤ → Type*} {B : Type*} [∀ d, AddCommGroup (A d)]
    [∀ d, Module ℚ (A d)] [AddCommGroup B] [Module ℚ B] (f g : DirectSum ℤ A →ₗ[ℚ] B)
    (h : ∀ (d : ℤ) (a : A d), f (DirectSum.lof ℚ ℤ A d a) = g (DirectSum.lof ℚ ℤ A d a))
    (y : DirectSum ℤ A) : f y = g y :=
  LinearMap.congr_fun (DirectSum.linearMap_ext ℚ fun d => LinearMap.ext fun a => h d a) y

/-- Algebra of the recurrence for a quotient line. Here `x` and `x'` are the hyperplane
operators, `l` is the operator of the quotient line on the larger bundle and `L` the one on the
base. If `l + x` sends the pullback of each generator to a multiple of the class coming from the
smaller bundle, then the Segre operations satisfy the recurrence. -/
theorem segre_recurrence_of_multiple {Y P P' : Type*} [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup P] [Module ℚ P] [AddCommGroup P'] [Module ℚ P'] (push : P →ₗ[ℚ] Y)
    (push' : P' →ₗ[ℚ] Y) (pull : Y →ₗ[ℚ] P) (pull' : Y →ₗ[ℚ] P') (i : P' →ₗ[ℚ] P)
    (x l : P →ₗ[ℚ] P) (x' : P' →ₗ[ℚ] P') (L : Y →ₗ[ℚ] Y) (n : ℕ)
    (hpush : ∀ a, push (i a) = push' a) (hx : ∀ a, i (x' a) = x (i a))
    (hl : ∀ y, l (pull y) = pull (L y))
    (hlow : ∀ y, push ((x ^ n) (pull y)) = 0) (h0 : ∀ y, push ((x ^ (n + 1)) (pull y)) = y)
    (h0' : ∀ y, push' ((x' ^ n) (pull' y)) = y)
    (G : Set Y) (hG : Submodule.span ℚ G = ⊤)
    (hmul : ∀ g ∈ G, ∃ c : ℚ, l (pull g) + x (pull g) = c • i (pull' g)) (k : ℕ) (y : Y) :
    push' ((x' ^ (n + (k + 1))) (pull' y)) =
      push ((x ^ (n + 1 + (k + 1))) (pull y)) + push ((x ^ (n + 1 + k)) (pull (L y))) := by
  have hcomm : ∀ (m : ℕ) (a : P'), i ((x' ^ m) a) = (x ^ m) (i a) :=
    fun m a => (Module.End.pow_apply_of_comp_eq (LinearMap.ext hx) m a).symm
  have hpow : ∀ (m : ℕ) (a : Y), push ((x ^ m) (l (pull a) + x (pull a))) =
      push ((x ^ m) (pull (L a))) + push ((x ^ (m + 1)) (pull a)) := fun m a => by
    rw [map_add, map_add, hl, pow_succ, Module.End.mul_apply]
  have hdiv : ∀ a : Y, l (pull a) + x (pull a) = i (pull' a) := by
    intro a
    have ha : a ∈ Submodule.span ℚ G := hG ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, hc⟩ := hmul g hg
      have hcg : g = c • g := by
        have h := hpow n g
        rw [hc, hlow, h0, zero_add, map_smul, map_smul, ← hcomm n (pull' g),
          hpush, h0'] at h
        exact h.symm
      rw [hc, ← map_smul, ← map_smul, ← hcg]
    | zero => simp only [map_zero, add_zero]
    | add a b _ _ ha hb =>
      rw [map_add pull, map_add l, map_add x, map_add pull', map_add i, ← ha, ← hb]
      exact add_add_add_comm _ _ _ _
    | smul r a _ ha =>
      rw [map_smul pull, map_smul l, map_smul x, map_smul pull', map_smul i, ← ha, smul_add]
  rw [← hpush, hcomm (n + (k + 1)) (pull' y), ← hdiv, hpow]
  have e1 : n + (k + 1) = n + 1 + k := by omega
  rw [e1, add_comm]
  rfl

end HodgeAtoms.Stack
