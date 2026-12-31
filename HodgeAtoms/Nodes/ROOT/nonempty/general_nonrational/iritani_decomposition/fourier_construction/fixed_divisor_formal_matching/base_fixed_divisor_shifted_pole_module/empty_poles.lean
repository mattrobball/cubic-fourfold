module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.antidiagonal_rank_strict_add
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Submodule.LinearMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.bulk_zero

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

/-- A separating family of divisor equations suffices at empty bulk. In a
separating direction one may subtract any multiple of the central parameter
without changing the equation. -/
theorem empty_bulk_poles_of_separating_characters
    {Γ H J U : Type*} [AddCommMonoid Γ] [IsCancelAdd Γ] [Finset.HasAntidiagonal Γ]
    [Ring H] [Algebra ℂ H] [Module (Polynomial ℂ) H] [LinearOrder J]
    (hpoint : ∀ a b : Γ, a + b = 0 → a = 0)
    (lam : H) (hact : ∀ p : Polynomial ℂ, ∀ y : H, p • y = Polynomial.aeval lam p * y)
    (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (bulk : J → H) (odd : J → Bool)
    (cor : Γ → ℕ → List H → Module.Dual (Polynomial ℂ) H)
    (ha : ∀ d k x y xs, cor d k ((x + y) :: xs) = cor d k (x :: xs) + cor d k (y :: xs))
    (hs : ∀ d k (p : Polynomial ℂ) x xs, cor d k ((p • x) :: xs) = p • cor d k (x :: xs))
    (ι : U → H) (ch : U → Γ → ℂ) (u : U)
    (n : Γ →+ ℕ) (hn : ∀ d, ch u d = (n d : ℂ))
    (hsep : ∀ d, d ≠ 0 → ∃ x, ch x d ≠ 0)
    (hη : ι u * ι u = lam * ι u)
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    let M d r y := genusZeroFundamentalSolution pairing bulk odd cor y false d 0 r
    ∀ (ρ : H →ₐ[ℂ] BorelCohomologyRing F ℂ),
      ρ lam = borelLambda F ℂ → ρ (ι u) = 0 →
      (∀ x, ∃ c : ℂ, IsNilpotent (ρ (ι x) - c • borelLambda F ℂ)) →
      (∀ ξ q, ρ ξ ^ q = 0 → ξ ^ (q : ℕ) * (lam - ι u) = 0) →
      (∀ x d r y, ch x d • M d (r+1) y + ι x * M d r y - M d r (ι x * y) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p => p.2 ≠ 0),
          ch x p.2 • M p.1 r (M p.2 1 y)) →
      (∀ a : ℤ → BorelCohomologyRing F ℂ, (Function.support a).Finite →
        ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
          (∀ j ∈ c.support, (j : ℕ) ≤ 0) ∧ BorelLoopExpansionAtInfinity F ℂ v a) →
      ∀ d y b, ∃ v, FixedDivisorBorelPartialFractions F D v ∧
        BorelLoopExpansionAtInfinity F ℂ v (fun i => ρ (if i ≤ 0 then
          genusZeroFundamentalSolution pairing bulk odd cor y b d 0 (-i).toNat else 0)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro D M ρ hρ hu hnil hk hQ hfin d y b
  let rank (e : Γ) := ((Finset.HasAntidiagonal.antidiagonal e).image Prod.fst).card
  have hr : ∀ e, ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, p.2 ≠ 0 → rank p.1 < rank e := by
    intro e p hp hne
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    exact antidiagonalRankStrictAdd hpoint p.1 p.2 hne
  let L (e : Γ) (r : ℕ) : H →ₗ[Polynomial ℂ] H := {
    toFun := M e r
    map_add' := fun x z => genusZeroFundamentalSolution_add pairing bulk odd cor ha x z false e 0 r
    map_smul' := fun p x => genusZeroFundamentalSolution_smul pairing bulk odd cor hs p x false e 0 r
  }
  have hm (e : Γ) (r : ℕ) (p : Polynomial ℂ) (x : H) : M e r (Polynomial.aeval lam p * x) =
      Polynomial.aeval lam p * M e r x := by
    rw [← hact, ← hact]
    exact map_smul (L e r) p x
  have hl (e r x) : M e r (lam * x) = lam * M e r x := by
    simpa only [Polynomial.aeval_X] using hm e r Polynomial.X x
  have he (i : ℤ) : ρ (if i ≤ 0 then
      genusZeroFundamentalSolution pairing bulk odd cor y b d 0 (-i).toNat else 0) =
      if i ≤ 0 then ρ (M d (-i).toNat y) else 0 := by
    unfold M
    split
    · cases (-i).toNat with
      | zero => simp [genusZeroFundamentalSolution_zero]
      | succ r => simp [genusZeroFundamentalSolution_succ]
    · exact map_zero ρ
  simp only [he]
  suffices h : ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
      (∀ j ∈ c.support, (j : ℕ) ≤ n d) ∧ BorelLoopExpansionAtInfinity F ℂ v
        (fun i => if i ≤ 0 then ρ (M d (-i).toNat y) else 0) by
    obtain ⟨v, p, c, hv, _, he'⟩ := h
    exact ⟨v, fixedDivisorBorelPartialFractions_of_presentation F D v p c hv, he'⟩
  refine base_pole_of_novikov_equations rank hr n (fun e p hp =>
    (map_add n p.1 p.2).symm.trans (congrArg n (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)))
    (map_zero n) lam (ι u) hη M (fun e r => map_add (L e r)) ?_ ?_ hl F ρ hρ hu ?_ ?_ hfin d y
  · intro e hne x
    simp [M, genusZeroFundamentalSolution_zero, hne]
  · intro r hne x
    cases r with
    | zero => exact (hne rfl).elim
    | succ r => simp [M, genusZeroFundamentalSolution_succ]
  · intro e _ r x
    simpa only [hn] using hQ u e r x
  · intro e hne _
    obtain ⟨x, hx⟩ := hsep e hne
    obtain ⟨c, hc⟩ := hnil x
    have ht : IsNilpotent (ρ (ι x - c • lam)) := by rwa [map_sub, map_smul, hρ]
    obtain ⟨q, hq⟩ := ht
    refine ⟨ι x - c • lam, ch x, q, hx, ⟨q, hq⟩, hk _ q hq, ?_⟩
    intro r z
    have hs' : M e r (c • lam * z) = c • lam * M e r z := by
      have hc' : Polynomial.aeval lam (Polynomial.C c * Polynomial.X) = c • lam := by
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
      rw [← hc']
      exact hm e r (Polynomial.C c * Polynomial.X) z
    have hsub (a b : H) : M e r (a - b) = M e r a - M e r b := map_sub (L e r) a b
    rw [sub_mul, sub_mul, hsub, hs', ← hQ x e r z]
    abel

end HodgeAtoms
