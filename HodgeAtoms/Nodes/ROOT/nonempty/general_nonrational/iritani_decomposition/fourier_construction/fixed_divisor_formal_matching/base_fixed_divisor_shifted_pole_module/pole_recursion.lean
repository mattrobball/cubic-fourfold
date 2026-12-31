module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.ev_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

open Classical

/-- A graded Novikov recursion with a quadratic direction produces only simple
poles through the degree of that direction. -/
theorem base_pole_level_recursion {Γ H : Type*} [AddCommMonoid Γ]
    [Finset.HasAntidiagonal Γ] [Ring H]
    (n : Γ → ℕ) (hn : ∀ d, ∀ p ∈ Finset.antidiagonal d, n p.1 + n p.2 = n d)
    (lam η : H) (hη : η * η = lam * η) (hn0 : n 0 = 0)
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := BorelCohomologyRing F ℂ
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    ∀ (V : Γ → H →+ (ℤ → A)) (M : Γ → H → H),
      (∀ d y, ∃ B : ℤ, ∀ i, B < i → V d y i = 0) →
      (∀ d y i, V d (lam * y) i = borelLambda F ℂ * V d y i) →
      (∀ d, d ≠ 0 → ∀ y i, (n d : ℂ) • V d y (i - 1) - V d (η * y) i =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
          (n p.2 : ℂ) • V p.1 (M p.2 y) i) →
      (∀ d, n d = 0 → ∀ y, (Function.support (V d y)).Finite) →
      (∀ a : ℤ → A, (Function.support a).Finite →
        ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
          (∀ j ∈ c.support, (j : ℕ) ≤ 0) ∧ BorelLoopExpansionAtInfinity F ℂ v a) →
      ∀ d y, ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ n d) ∧ BorelLoopExpansionAtInfinity F ℂ v (V d y) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
  let E (k : ℕ) := fun j : ℕ+ => if (j : ℕ) ≤ k then D j else 0
  let P (k : ℕ) (a : ℤ → BorelCohomologyRing F ℂ) :=
    ∃ v, FixedDivisorBorelPartialFractions F (E k) v ∧ BorelLoopExpansionAtInfinity F ℂ v a
  have spec (k : ℕ) (a : ℤ → BorelCohomologyRing F ℂ) : P k a ↔
      ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ k) ∧ BorelLoopExpansionAtInfinity F ℂ v a := by
    constructor
    · rintro ⟨v, hv, ha⟩
      obtain ⟨p, c, hp, hc⟩ := (fixedDivisorBorelPartialFractions_bound_iff F D k v).mp hv
      exact ⟨v, p, c, hp, hc, ha⟩
    · rintro ⟨v, p, c, hp, hc, ha⟩
      exact ⟨v, (fixedDivisorBorelPartialFractions_bound_iff F D k v).mpr ⟨p, c, hp, hc⟩, ha⟩
  intro _ _ V M hb hlam hQ h0 hfin d y
  apply (spec _ _).mp
  refine pole_level_induction n hn lam η hη (borelLambda F ℂ) V M hb hlam hQ hn0 h0 P
    (fun a h => (spec 0 a).mpr (hfin a h)) ?_ ?_ ?_ ?_ ?_ d y
  · intro k l a hkl ha
    obtain ⟨v, p, c, hp, hc, hv⟩ := (spec k a).mp ha
    exact (spec l a).mpr ⟨v, p, c, hp, fun j hj => (hc j hj).trans hkl, hv⟩
  · rintro k a b ⟨v, hv, ha⟩ ⟨w, hw, hb'⟩
    exact ⟨v + w, fixedDivisorBorelPartialFractions_add F (E k) v w hv hw,
      borelLoopExpansionAtInfinity_add F ℂ ha hb'⟩
  · rintro k r a ⟨v, hv, ha⟩
    exact ⟨r • v, fixedDivisorBorelPartialFractions_smul F (E k) r v hv,
      borelLoopExpansionAtInfinity_smul F ℂ r ha⟩
  · rintro k a ⟨v, hv, ha⟩
    have ht := fixedDivisorBorelPartialFractions_ev_mul F (E k) (LaurentPolynomial.T (-1)) v hv
    rw [fixedDivisorBorelLaurentEvaluation_T_neg_one F] at ht
    exact ⟨_, ht, borelLoopExpansionAtInfinity_z_inv_mul F ha⟩
  · intro k a hba ha
    exact (spec (k + 1) a).mpr (base_pole_division F k a hba ((spec k _).mp ha))

end HodgeAtoms
