module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- A family `M` of central elements which satisfies the cocycle rule for steps of one satisfies it
for all steps. -/
private theorem cocycle_of_step {P : Type*} [Ring P] (T : ℤ → P → P) (M : ℤ → P)
    (hmul : ∀ t x y, T t (x * y) = T t x * T t y) (hone : ∀ t, T t 1 = 1)
    (hcomp : ∀ s t x, T s (T t x) = T (s + t) x) (hcen : ∀ t x, x * M t = M t * x)
    (h0 : M 0 = 1) (hstep : ∀ t, M t * T t (M 1) = M (t + 1)) (s t : ℤ) :
    M s * T s (M t) = M (s + t) := by
  have hinv : T (-1) (M 1) * M (-1) = 1 := by
    rw [hcen, hstep (-1), neg_add_cancel, h0]
  induction t using Int.induction_on with
  | zero => rw [h0, hone, mul_one, add_zero]
  | succ n ih => rw [← hstep n, hmul, hcomp, ← mul_assoc, ih, hstep, add_assoc]
  | pred n ih =>
    have e : (-(n : ℤ)) = -(n : ℤ) - 1 + 1 := by ring
    have hu : T (s + (-(n : ℤ) - 1)) (M 1) * T (s + -(n : ℤ)) (M (-1)) = 1 := by
      have : T (s + (-(n : ℤ) - 1)) (M 1) = T (s + -(n : ℤ)) (T (-1) (M 1)) := by
        rw [hcomp]; congr 1; ring
      rw [this, ← hmul, hinv, hone]
    have hl : M s * T s (M (-(n : ℤ) - 1)) * T (s + (-(n : ℤ) - 1)) (M 1) =
        M (s + (-(n : ℤ) - 1)) * T (s + (-(n : ℤ) - 1)) (M 1) := by
      rw [hstep, mul_assoc, ← hcomp, ← hmul, hstep, ← e, ih]
      congr 1; ring
    calc M s * T s (M (-(n : ℤ) - 1))
        = M s * T s (M (-(n : ℤ) - 1)) * (T (s + (-(n : ℤ) - 1)) (M 1) *
            T (s + -(n : ℤ)) (M (-1))) := by rw [hu, mul_one]
      _ = M (s + (-(n : ℤ) - 1)) * (T (s + (-(n : ℤ) - 1)) (M 1) *
            T (s + -(n : ℤ)) (M (-1))) := by rw [← mul_assoc, hl, mul_assoc]
      _ = M (s + (-(n : ℤ) - 1)) := by rw [hu, mul_one]

/-- The operators of a shift given on three components. The coefficients of a series lie in `V`,
which is identified with a product of three algebras. On each component a shift by `k` moves the
exponent, applies an algebra automorphism `T k` and multiplies by a central element `M k`, where
the `M k` satisfy the cocycle rule. Then there is a linear operator for every offset and every
shift, and the operators compose by adding offsets and shifts. -/
@[blueprint "shift_operator_of_components"]
theorem exists_shift_operator_of_components {G I V P₁ P₂ P₃ : Type*} [AddCommGroup G]
    [AddCommGroup V] [Module ℂ V] [Ring P₁] [Algebra ℂ P₁] [Ring P₂] [Algebra ℂ P₂]
    [Ring P₃] [Algebra ℂ P₃] (ρ : V ≃ₗ[ℂ] P₁ × P₂ × P₃)
    (T₁ : ℤ → P₁ ≃ₐ[ℂ] P₁) (T₂ : ℤ → P₂ ≃ₐ[ℂ] P₂) (T₃ : ℤ → P₃ ≃ₐ[ℂ] P₃)
    (M₁ : ℤ → P₁) (M₂ : ℤ → P₂) (M₃ : ℤ → P₃) (o₁ o₂ o₃ : ℤ → G)
    (hT₁ : ∀ s t x, T₁ s (T₁ t x) = T₁ (s + t) x) (hT₂ : ∀ s t x, T₂ s (T₂ t x) = T₂ (s + t) x)
    (hT₃ : ∀ s t x, T₃ s (T₃ t x) = T₃ (s + t) x)
    (hc₁ : ∀ t x, x * M₁ t = M₁ t * x) (hc₂ : ∀ t x, x * M₂ t = M₂ t * x)
    (hc₃ : ∀ t x, x * M₃ t = M₃ t * x)
    (h0₁ : M₁ 0 = 1) (h0₂ : M₂ 0 = 1) (h0₃ : M₃ 0 = 1)
    (hs₁ : ∀ t, M₁ t * T₁ t (M₁ 1) = M₁ (t + 1)) (hs₂ : ∀ t, M₂ t * T₂ t (M₂ 1) = M₂ (t + 1))
    (hs₃ : ∀ t, M₃ t * T₃ t (M₃ 1) = M₃ (t + 1))
    (ho₁ : ∀ s t, o₁ (s + t) = o₁ s + o₁ t) (ho₂ : ∀ s t, o₂ (s + t) = o₂ s + o₂ t)
    (ho₃ : ∀ s t, o₃ (s + t) = o₃ s + o₃ t) :
    ∃ Ψ : G → ℤ → (G → I → V) →ₗ[ℂ] (G → I → V),
      (∀ o k o' k' v, Ψ o k (Ψ o' k' v) = Ψ (o + o') (k + k') v) ∧
      ∀ o k v d i,
        (ρ (Ψ o k v d i)).1 = M₁ k * T₁ k (ρ (v (d - o - o₁ k) i)).1 ∧
        (ρ (Ψ o k v d i)).2.1 = M₂ k * T₂ k (ρ (v (d - o - o₂ k) i)).2.1 ∧
        (ρ (Ψ o k v d i)).2.2 = M₃ k * T₃ k (ρ (v (d - o - o₃ k) i)).2.2 := by
  have c₁ := cocycle_of_step (fun t x => T₁ t x) M₁ (fun t => map_mul (T₁ t))
    (fun t => map_one (T₁ t)) hT₁ hc₁ h0₁ hs₁
  have c₂ := cocycle_of_step (fun t x => T₂ t x) M₂ (fun t => map_mul (T₂ t))
    (fun t => map_one (T₂ t)) hT₂ hc₂ h0₂ hs₂
  have c₃ := cocycle_of_step (fun t x => T₃ t x) M₃ (fun t => map_mul (T₃ t))
    (fun t => map_one (T₃ t)) hT₃ hc₃ h0₃ hs₃
  let Ψ : G → ℤ → (G → I → V) →ₗ[ℂ] (G → I → V) := fun o k =>
    { toFun := fun v d i => ρ.symm (M₁ k * T₁ k (ρ (v (d - o - o₁ k) i)).1,
        M₂ k * T₂ k (ρ (v (d - o - o₂ k) i)).2.1, M₃ k * T₃ k (ρ (v (d - o - o₃ k) i)).2.2)
      map_add' := by
        intro v w
        funext d i
        refine Eq.trans (congrArg ρ.symm ?_) (map_add ρ.symm _ _)
        simp only [Pi.add_apply, map_add, Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk]
      map_smul' := by
        intro c v
        funext d i
        refine Eq.trans (congrArg ρ.symm ?_) (map_smul ρ.symm c _)
        simp only [Pi.smul_apply, map_smul, Prod.smul_fst, Prod.smul_snd, mul_smul_comm,
          Prod.smul_mk] }
  have hΨ : ∀ o k v d i, ρ (Ψ o k v d i) = (M₁ k * T₁ k (ρ (v (d - o - o₁ k) i)).1,
      M₂ k * T₂ k (ρ (v (d - o - o₂ k) i)).2.1, M₃ k * T₃ k (ρ (v (d - o - o₃ k) i)).2.2) :=
    fun o k v d i => ρ.apply_symm_apply _
  refine ⟨Ψ, fun o k o' k' v => ?_, fun o k v d i => ?_⟩
  · funext d i
    apply ρ.injective
    have e₁ : d - o - o₁ k - o' - o₁ k' = d - (o + o') - o₁ (k + k') := by rw [ho₁]; abel
    have e₂ : d - o - o₂ k - o' - o₂ k' = d - (o + o') - o₂ (k + k') := by rw [ho₂]; abel
    have e₃ : d - o - o₃ k - o' - o₃ k' = d - (o + o') - o₃ (k + k') := by rw [ho₃]; abel
    rw [hΨ o k, hΨ (o + o')]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show M₁ k * T₁ k (ρ (Ψ o' k' v (d - o - o₁ k) i)).1 = _
      rw [hΨ, map_mul, hT₁, ← mul_assoc, e₁]
      exact congrArg (· * T₁ (k + k') (ρ (v (d - (o + o') - o₁ (k + k')) i)).1) (c₁ k k')
    · show M₂ k * T₂ k (ρ (Ψ o' k' v (d - o - o₂ k) i)).2.1 = _
      rw [hΨ, map_mul, hT₂, ← mul_assoc, e₂]
      exact congrArg (· * T₂ (k + k') (ρ (v (d - (o + o') - o₂ (k + k')) i)).2.1) (c₂ k k')
    · show M₃ k * T₃ k (ρ (Ψ o' k' v (d - o - o₃ k) i)).2.2 = _
      rw [hΨ, map_mul, hT₃, ← mul_assoc, e₃]
      exact congrArg (· * T₃ (k + k') (ρ (v (d - (o + o') - o₃ (k + k')) i)).2.2) (c₃ k k')
  · rw [hΨ]
    exact ⟨rfl, rfl, rfl⟩

/-- Shifted words from their components. Let `S k R` be the shift by `k` of the series `inp R`, given
on each of the three components by the rule of `exists_shift_operator_of_components`. Then the shift
by zero is the series itself, and the word with offset `o` and shift `k` of a family of inputs is the
value of a linear operator, depending only on `o` and `k`, at the word with offset and shift zero.
The operators compose by adding offsets and shifts. -/
@[blueprint "shifted_word_operator_of_components"]
theorem exists_word_operator_of_components {G I V P₁ P₂ P₃ rat : Type*} [AddCommGroup G]
    [AddCommGroup V] [Module ℂ V] [Ring P₁] [Algebra ℂ P₁] [Ring P₂] [Algebra ℂ P₂]
    [Ring P₃] [Algebra ℂ P₃] (ρ : V ≃ₗ[ℂ] P₁ × P₂ × P₃)
    (T₁ : ℤ → P₁ ≃ₐ[ℂ] P₁) (T₂ : ℤ → P₂ ≃ₐ[ℂ] P₂) (T₃ : ℤ → P₃ ≃ₐ[ℂ] P₃)
    (M₁ : ℤ → P₁) (M₂ : ℤ → P₂) (M₃ : ℤ → P₃) (o₁ o₂ o₃ : ℤ → G)
    (hT₁ : ∀ s t x, T₁ s (T₁ t x) = T₁ (s + t) x) (hT₂ : ∀ s t x, T₂ s (T₂ t x) = T₂ (s + t) x)
    (hT₃ : ∀ s t x, T₃ s (T₃ t x) = T₃ (s + t) x)
    (hz₁ : ∀ x, T₁ 0 x = x) (hz₂ : ∀ x, T₂ 0 x = x) (hz₃ : ∀ x, T₃ 0 x = x)
    (hc₁ : ∀ t x, x * M₁ t = M₁ t * x) (hc₂ : ∀ t x, x * M₂ t = M₂ t * x)
    (hc₃ : ∀ t x, x * M₃ t = M₃ t * x)
    (h0₁ : M₁ 0 = 1) (h0₂ : M₂ 0 = 1) (h0₃ : M₃ 0 = 1)
    (hs₁ : ∀ t, M₁ t * T₁ t (M₁ 1) = M₁ (t + 1)) (hs₂ : ∀ t, M₂ t * T₂ t (M₂ 1) = M₂ (t + 1))
    (hs₃ : ∀ t, M₃ t * T₃ t (M₃ 1) = M₃ (t + 1))
    (ho₁ : ∀ s t, o₁ (s + t) = o₁ s + o₁ t) (ho₂ : ∀ s t, o₂ (s + t) = o₂ s + o₂ t)
    (ho₃ : ∀ s t, o₃ (s + t) = o₃ s + o₃ t)
    (S : ℤ → rat → G → V) (inp : rat → G → V)
    (hS : ∀ k R d, (ρ (S k R d)).1 = M₁ k * T₁ k (ρ (inp R (d - o₁ k))).1 ∧
      (ρ (S k R d)).2.1 = M₂ k * T₂ k (ρ (inp R (d - o₂ k))).2.1 ∧
      (ρ (S k R d)).2.2 = M₃ k * T₃ k (ρ (inp R (d - o₃ k))).2.2) :
    (∀ R d, S 0 R d = inp R d) ∧
    ∃ Ψ : G → ℤ → (G → I → V) →ₗ[ℂ] (G → I → V),
      (∀ o k o' k' v, Ψ o k (Ψ o' k' v) = Ψ (o + o') (k + k') v) ∧
      ∀ o k (R : I → rat),
        (fun d i => S k (R i) (d - o)) = Ψ o k (fun d i => S 0 (R i) (d - 0)) := by
  have z₁ : o₁ 0 = 0 := by simpa using ho₁ 0 0
  have z₂ : o₂ 0 = 0 := by simpa using ho₂ 0 0
  have z₃ : o₃ 0 = 0 := by simpa using ho₃ 0 0
  have hzero : ∀ R d, S 0 R d = inp R d := by
    intro R d
    apply ρ.injective
    obtain ⟨h₁, h₂, h₃⟩ := hS 0 R d
    rw [h0₁, one_mul, hz₁, z₁, sub_zero] at h₁
    rw [h0₂, one_mul, hz₂, z₂, sub_zero] at h₂
    rw [h0₃, one_mul, hz₃, z₃, sub_zero] at h₃
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  obtain ⟨Ψ, hcomp, hΨ⟩ := exists_shift_operator_of_components (I := I) ρ T₁ T₂ T₃ M₁ M₂ M₃ o₁ o₂ o₃
    hT₁ hT₂ hT₃ hc₁ hc₂ hc₃ h0₁ h0₂ h0₃ hs₁ hs₂ hs₃ ho₁ ho₂ ho₃
  refine ⟨hzero, Ψ, hcomp, fun o k R => ?_⟩
  funext d i
  apply ρ.injective
  obtain ⟨h₁, h₂, h₃⟩ := hS k (R i) (d - o)
  obtain ⟨g₁, g₂, g₃⟩ := hΨ o k (fun d i => S 0 (R i) (d - 0)) d i
  simp only [sub_zero, hzero] at g₁ g₂ g₃ ⊢
  exact Prod.ext (h₁.trans g₁.symm) (Prod.ext (h₂.trans g₂.symm) (h₃.trans g₃.symm))

end HodgeAtoms
