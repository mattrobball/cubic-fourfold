module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

namespace HodgeAtoms.FormalRuling

open Finsupp

variable {I B : Type*} [Ring B]

/-- A column system with identity nonnegative part recovers every finite input. -/
theorem finiteLoop_positive_injective
    (T : (ℕ × I →₀ B) →ₗ[B] (ℤ → I → B))
    (h : ∀ (x : ℕ × I) (n : ℕ) (a : I),
      T (single x 1) n a = (single x (1 : B)) (n, a)) :
    (∀ v (n : ℕ) a, T v n a = v (n, a)) ∧ Function.Injective T := by
  have pos (v : ℕ × I →₀ B) (n : ℕ) (a : I) : T v n a = v (n, a) := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hf, hg]
    | single x b =>
      rw [← Finsupp.smul_single_one x b, map_smul]
      simp only [Pi.smul_apply, Finsupp.smul_apply, h]
  refine ⟨pos, fun u v huv => ?_⟩
  ext ⟨n,a⟩
  rw [← pos u, ← pos v, huv]

/-- A shifted primary system factors the tangent columns by a triangular change
of finite inputs. The inverse reads off the nonnegative modes of the output. -/
theorem finiteLoop_factorization [Fintype I]
    (T M : (ℕ × I →₀ B) →ₗ[B] (ℤ → I → B))
    (Z : (ℕ × I →₀ B) →ₗ[B] (ℕ × I →₀ B))
    (z : (ℤ → I → B) →ₗ[B] (ℤ → I → B))
    (c : ℕ → I → I → B)
    (hpos : ∀ (x : ℕ × I) (n : ℕ) (a : I),
      T (single x 1) n a = (single x (1 : B)) (n, a))
    (hZ : ∀ k a, Z (single (k,a) 1) = single (k+1,a) 1)
    (hM : ∀ a, M (single (0,a) 1) = T (single (0,a) 1))
    (hshift : ∀ v, M (Z v) = z (M v))
    (hstar : ∀ k a, z (T (single (k,a) 1)) = T (single (k+1,a) 1) +
      ∑ f, c k a f • T (single (0,f) 1)) :
    ∃ φ : (ℕ × I →₀ B) →ₗ[B] (ℕ × I →₀ B),
      (∀ a, φ (single (0,a) 1) = single (0,a) 1) ∧
      (∀ k a, φ (single (k+1,a) 1) = Z (φ (single (k,a) 1)) -
        ∑ f, c k a f • single (0,f) 1) ∧
      (∀ v, M (φ v) = T v) ∧ Function.Bijective φ ∧ Function.Injective M ∧
      (∀ v w, (∀ (n : ℕ) a, M w n a = v (n,a)) → T v = M w ∧ φ v = w) := by
  let p : ℕ → I → (ℕ × I →₀ B) := Nat.rec (fun a => single (0,a) 1)
    (fun k prev a => Z (prev a) - ∑ f, c k a f • single (0,f) 1)
  let φ := Finsupp.linearCombination B (fun x : ℕ × I => p x.1 x.2)
  have hp (k : ℕ) (a : I) : φ (single (k,a) 1) = p k a := by
    simp only [φ, linearCombination_single, one_smul]
  have base (a : I) : φ (single (0,a) 1) = single (0,a) 1 := hp 0 a
  have step (k : ℕ) (a : I) : φ (single (k+1,a) 1) = Z (φ (single (k,a) 1)) -
      ∑ f, c k a f • single (0,f) 1 := by
    rw [hp, hp]
  have fac (v : ℕ × I →₀ B) : M (φ v) = T v := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single x b =>
      obtain ⟨k,a⟩ := x
      rw [← Finsupp.smul_single_one (k,a) b, map_smul, map_smul, map_smul]
      apply congrArg (b • ·)
      induction k with
      | zero => rw [base, hM]
      | succ k ih =>
        rw [step, map_sub, hshift, ih, hstar, map_sum]
        simp only [map_smul, hM, add_sub_cancel_right]
  have primary (a : I) : single (0,a) 1 ∈ LinearMap.range φ := ⟨_, base a⟩
  have stable (v : ℕ × I →₀ B) : Z (φ v) ∈ LinearMap.range φ := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, map_add]
      exact (LinearMap.range φ).add_mem hu hv
    | single x b =>
      obtain ⟨k,a⟩ := x
      rw [← Finsupp.smul_single_one (k,a) b, map_smul, map_smul]
      apply (LinearMap.range φ).smul_mem
      rw [← sub_add_cancel (Z (φ (single (k,a) 1))) (∑ f, c k a f • single (0,f) 1),
        ← step]
      exact (LinearMap.range φ).add_mem (φ.mem_range_self _)
        ((LinearMap.range φ).sum_mem fun f _ => (LinearMap.range φ).smul_mem _ (primary f))
  have onto (w : ℕ × I →₀ B) : w ∈ LinearMap.range φ := by
    induction w using Finsupp.induction_linear with
    | zero => exact (LinearMap.range φ).zero_mem
    | add u v hu hv => exact (LinearMap.range φ).add_mem hu hv
    | single x b =>
      obtain ⟨k,a⟩ := x
      rw [← Finsupp.smul_single_one (k,a) b]
      apply (LinearMap.range φ).smul_mem
      induction k with
      | zero => exact primary a
      | succ k ih =>
        obtain ⟨v,hv⟩ := ih
        rw [← hZ, ← hv]
        exact stable v
  obtain ⟨pos, inj⟩ := finiteLoop_positive_injective T hpos
  refine ⟨φ, base, step, fac, ⟨?_, onto⟩, ?_, ?_⟩
  · intro u v h
    apply inj
    rw [← fac, ← fac v, h]
  · intro u v
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,rfl⟩ := onto v
    rw [fac, fac]
    exact fun h => congrArg φ (inj h)
  · intro v w h
    obtain ⟨u,rfl⟩ := onto w
    have huv : u = v := by
      ext ⟨n,a⟩
      rw [← pos u, ← fac, h]
    subst v
    exact ⟨(fac u).symm, rfl⟩

end HodgeAtoms.FormalRuling
