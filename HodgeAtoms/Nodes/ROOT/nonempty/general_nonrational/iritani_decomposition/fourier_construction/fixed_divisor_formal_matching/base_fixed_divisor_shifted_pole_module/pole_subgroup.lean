module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.ev_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Sequences restricting to the positive simple-pole module form a subgroup
stable under positive polynomial shifts and division by the loop parameter. -/
theorem base_pole_subgroup {H : Type*} [AddCommGroup H] [Module (Polynomial ℂ) H]
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    let P (a : ℤ → BorelCohomologyRing F ℂ) :=
      ∃ v, FixedDivisorBorelPartialFractions F D v ∧ BorelLoopExpansionAtInfinity F ℂ v a
    ∀ (ρ : H →+ BorelCohomologyRing F ℂ),
      (∀ (p : Polynomial ℂ) (x : H), ρ (p • x) = Polynomial.aeval (borelLambda F ℂ) p * ρ x) →
      ∃ S : AddSubgroup (ℤ → H),
        (∀ a, a ∈ S ↔ P (fun i => ρ (a i))) ∧
        (∀ (a : ℤ → H) (c : Polynomial ℂ) (n : ℕ), a ∈ S → (fun i => c • a (i - n)) ∈ S) ∧
        (∀ a ∈ S, (fun i => a (i + 1)) ∈ S) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro D P ρ hρ
  let S : AddSubgroup (ℤ → H) := {
    carrier := {a | P (fun i => ρ (a i))}
    zero_mem' := by
      change P (fun _ => ρ 0)
      rw [map_zero]
      exact ⟨0, fixedDivisorBorelPartialFractions_zero F D, borelLoopExpansionAtInfinity_zero F ℂ⟩
    add_mem' := by
      rintro a b ⟨v, hv, ha⟩ ⟨w, hw, hb⟩
      change P (fun i => ρ (a i + b i))
      simp only [map_add]
      exact ⟨v + w, fixedDivisorBorelPartialFractions_add F D v w hv hw,
        borelLoopExpansionAtInfinity_add F ℂ ha hb⟩
    neg_mem' := by
      rintro a ⟨v, hv, ha⟩
      change P (fun i => ρ (-a i))
      simp only [map_neg]
      refine ⟨(-1 : ℂ) • v, fixedDivisorBorelPartialFractions_smul F D (-1) v hv, ?_⟩
      simpa only [neg_one_smul] using borelLoopExpansionAtInfinity_smul F ℂ (-1) ha
  }
  refine ⟨S, fun _ => Iff.rfl, ?_, ?_⟩
  · intro a c n ha
    change P (fun i => ρ (c • a (i - n)))
    simp only [hρ]
    exact base_pole_polynomial_shift F (fun i => ρ (a i)) c n ha
  · rintro a ⟨v, hv, ha⟩
    have ht := fixedDivisorBorelPartialFractions_ev_mul F D (LaurentPolynomial.T (-1)) v hv
    rw [fixedDivisorBorelLaurentEvaluation_T_neg_one F] at ht
    exact ⟨_, ht, borelLoopExpansionAtInfinity_z_inv_mul F ha⟩

end HodgeAtoms
