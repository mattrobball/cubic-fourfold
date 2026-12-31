module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division_algebra

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- Dividing by one new shifted pole `lambda - (k+1) z` adds the simple pole at `k+1` and
lowers the pole bound by the expansion relation. -/
theorem base_pole_division (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (k : ℕ) (a : ℤ → BorelCohomologyRing F ℂ),
      (∃ B : ℤ, ∀ i, B < i → a i = 0) →
      (∃ v p c, FixedDivisorBorelPartialFractionPresentation F
          (fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F) v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ k) ∧ BorelLoopExpansionAtInfinity F ℂ v
          (fun i => ((k + 1 : ℕ) : ℂ) • a (i - 1) - borelLambda F ℂ * a i)) →
      ∃ v p c, FixedDivisorBorelPartialFractionPresentation F
          (fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F) v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ k + 1) ∧ BorelLoopExpansionAtInfinity F ℂ v a := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro k a hb h
  obtain ⟨v, p, c, hpres, hsupp, hv⟩ := h
  have hexp := pole_division_expansion F (k + 1) (Nat.succ_pos k) a hb v hv
  obtain ⟨p', c', hpres', hsupp'⟩ := presentation_pole_division F k v p c hpres hsupp
  exact ⟨-(Ring.inverse (localizedLambda F - ((k + 1 : ℕ) : ℂ) • localizedZ F)) * v,
    p', c', hpres', hsupp', hexp⟩

end HodgeAtoms
