module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.novikov_sequence

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

open Classical

/-- The degree-zero bulk step using only restriction, the Novikov equations,
and the two types of divisor directions. -/
theorem base_pole_of_novikov_equations {Γ H : Type*} [AddCommMonoid Γ]
    [Finset.HasAntidiagonal Γ] [Ring H] [Algebra ℂ H]
    (rank : Γ → ℕ)
    (hrank : ∀ d, ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, p.2 ≠ 0 → rank p.1 < rank d)
    (n : Γ → ℕ) (hn : ∀ d, ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, n p.1 + n p.2 = n d)
    (hn0 : n 0 = 0) (lam η : H) (hη : η * η = lam * η)
    (M : Γ → ℕ → H → H)
    (hadd : ∀ d r x y, M d r (x + y) = M d r x + M d r y)
    (hz : ∀ d, d ≠ 0 → ∀ y, M d 0 y = 0)
    (hinit : ∀ r, r ≠ 0 → ∀ y, M 0 r y = 0)
    (hlam : ∀ d r y, M d r (lam * y) = lam * M d r y)
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    let Q (ξ : H) (c : Γ → ℂ) (d : Γ) := ∀ r y,
      c d • M d (r + 1) y + ξ * M d r y - M d r (ξ * y) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p => p.2 ≠ 0),
          c p.2 • M p.1 r (M p.2 1 y)
    ∀ (ρ : H →ₐ[ℂ] BorelCohomologyRing F ℂ),
      ρ lam = borelLambda F ℂ → ρ η = 0 →
      (∀ d, d ≠ 0 → Q η (fun e => (n e : ℂ)) d) →
      (∀ d, d ≠ 0 → n d = 0 → ∃ (ξ : H) (c : Γ → ℂ) (q : ℕ),
        c d ≠ 0 ∧ IsNilpotent (ρ ξ) ∧ ξ ^ q * (lam - η) = 0 ∧ Q ξ c d) →
      (∀ a : ℤ → BorelCohomologyRing F ℂ, (Function.support a).Finite →
        ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
          (∀ j ∈ c.support, (j : ℕ) ≤ 0) ∧ BorelLoopExpansionAtInfinity F ℂ v a) →
      ∀ d y, ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ n d) ∧ BorelLoopExpansionAtInfinity F ℂ v
          (fun i => if i ≤ 0 then ρ (M d (-i).toNat y) else 0) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro D Q ρ hρ hη0 hQ hdir hfin
  let V (d : Γ) : H →+ (ℤ → BorelCohomologyRing F ℂ) := AddMonoidHom.mk'
    (fun y i => if i ≤ 0 then ρ (M d (-i).toNat y) else 0) (by
      intro x y
      funext i
      by_cases hi : i ≤ 0 <;> simp [hi, hadd])
  have hb (d : Γ) (y : H) : ∃ B : ℤ, ∀ i, B < i → V d y i = 0 :=
    ⟨0, fun i hi => ite_eq_right (not_le.mpr hi)⟩
  have hl (d : Γ) (y : H) (i : ℤ) :
      V d (lam * y) i = borelLambda F ℂ * V d y i := by
    change (if i ≤ 0 then ρ (M d (-i).toNat (lam * y)) else 0) =
      borelLambda F ℂ * (if i ≤ 0 then ρ (M d (-i).toNat y) else 0)
    by_cases hi : i ≤ 0 <;> simp [hi, hlam, hρ]
  have he (d : Γ) (hd : d ≠ 0) (y : H) (i : ℤ) :
      (n d : ℂ) • V d y (i - 1) - V d (η * y) i =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p => p.2 ≠ 0),
          (n p.2 : ℂ) • V p.1 (M p.2 1 y) i := by
    have h := novikov_restricted_sequence_equation ρ M η (fun e => (n e : ℂ))
      d (hz d hd) (hQ d hd) y i
    rw [hη0, zero_mul, add_zero] at h
    exact h
  refine base_pole_level_recursion n hn lam η hη hn0 F V (fun d => M d 1)
    hb hl he ?_ hfin
  refine zero_degree_finite_support rank hrank n hn lam (lam - η) (borelLambda F ℂ)
    ?_ V (fun d => M d 1) hb ?_ hl ?_ ?_
  · intro x hx
    apply borelLambda_aeval_mul_eq_zero F (fun _ _ => rfl) Polynomial.X Polynomial.X_ne_zero x
    rwa [Polynomial.aeval_X]
  · intro y
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro i hi
    change i = 0
    by_contra hne
    apply hi
    change (if i ≤ 0 then ρ (M 0 (-i).toNat y) else 0) = 0
    split
    · rw [hinit _ (by omega), map_zero]
    · rfl
  · intro d hd hnd y i
    have h := he d hd y i
    have hs : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p => p.2 ≠ 0),
        (n p.2 : ℂ) • V p.1 (M p.2 1 y) i) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hh := hn d p (Finset.mem_filter.mp hp).1
      rw [show n p.2 = 0 by omega, Nat.cast_zero, zero_smul]
    rw [hs, hnd, Nat.cast_zero, zero_smul, zero_sub, neg_eq_zero] at h
    rw [sub_mul, map_sub, Pi.sub_apply, h, sub_zero]
  · intro d hd hnd
    obtain ⟨ξ, c, q, hc, hnil, hpow, hq⟩ := hdir d hd hnd
    exact ⟨ξ, c, ρ ξ, q, hc, hnil, hpow,
      novikov_restricted_sequence_equation ρ M ξ c d (hz d hd) hq⟩

end HodgeAtoms
