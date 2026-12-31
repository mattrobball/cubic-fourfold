module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_lines
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_transfer_of_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_uniform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_correlator_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_word_expansion

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

theorem contact_correlator_of_stage_words
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (δ : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
    (E : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (P : ℕ → Prop)
    (hw : ∀ β : representedStableMapNumericalFiber Y δ,
      ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ r ∈ K, P r) (l e : ℕ) (N : ℕ → ℕ),
        ∀ (st : ℕ), 2 ≤ st → ∀ (F : FiniteBorelDescendantStage PUnit.{1} (n + 2) st (2 * st)
      (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st)),
          IsGeometricStableMapBorelStage Y (n + 2) β.val.2 st F →
          ∃ O : ContactStageOperators F
      (borelStageRestriction (ComplexPoint Y.over) st E)
      (borelStageRestriction (ComplexPoint Y.over) st (borelLambda (ComplexPoint Y.over) ℂ)), O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ r ∈ K, P r) (e : ℕ) (N : ℕ → ℕ)
        (s : Finset ℕ) (k i a : ℕ → ℕ),
        (MvPolynomial.X false ^ e *
          ∏ r ∈ K, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N r :
            MvPolynomial Bool ℕ) =
          ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j) ∧
        ∀ (q : ℕ) (xs : List H), xs.length = n + 1 → ∀ b : H,
          ∑ j ∈ s, Polynomial.C (a j : ℂ) * cor δ (q + k j) xs (E ^ (i j + 1) * b) = 0 := by
  classical
  refine fun B cor hgeo => ?_
  let I := ↥(representedStableMapNumericalFiber Y δ)
  let Stage := fun st => FiniteBorelDescendantStage PUnit.{1} (n + 2) st (2 * st)
    (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st)
  let J := fun β : I => Σ st : {s : ℕ // 2 ≤ s},
    {F : Stage st.val // IsGeometricStableMapBorelStage Y (n + 2) β.val.2 st.val F}
  let R := fun (β : I) (j : J β) =>
    Module.End ℚ (DirectSum ℤ (rationalChowGroup (j.2.val.M PUnit.unit).X))
  choose K h0 hp l e N hz using hw
  let O := fun (β : I) (j : J β) =>
    (hz β j.1.val j.1.property j.2.val j.2.property).choose
  obtain ⟨K', h0', hp', l', e', N', hw'⟩ :=
    contact_stage_word_uniform J R (fun β j => (O β j).divisor.op)
      (fun β j => (O β j).psi) (fun β j => (O β j).weight.op)
      (fun β j => (O β j).commute) P
      (fun β => ⟨K β, h0 β, hp β, l β, e β, N β, fun j =>
        (hz β j.1.val j.1.property j.2.val j.2.property).choose_spec⟩)
  obtain ⟨s, k, i, a, hnat, hdeg⟩ := contactProduct_nat_expansion K' e' N'
  refine ⟨K', h0', hp', e', N', s, k, i, a, hnat, ?_⟩
  refine correlator_contact_relation_of_single_stage Y δ n s k i
    (fun j => Polynomial.C (a j : ℂ)) l' B cor hgeo E ?_
  intro st hst β F hF q gam
  by_cases hu : δ = 0 ∧ n + 2 < 3
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
    rw [finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ _ _ _ hu, smul_zero]
  let t : J β := ⟨⟨st, hst⟩, F, hF⟩
  have hv := contact_stage_transfer_of_word Y δ n st E F (O β t)
    K' l' e' N' s k i a hnat hdeg (hw' β t) hu q gam
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hv
  by_cases ha : (a j : ℂ) = 0
  · simp [ha]
  · rw [Polynomial.support_C ha, Finset.sum_singleton, Polynomial.coeff_C_zero]

end HodgeAtoms
