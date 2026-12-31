module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Data.FinEnum.Option
import Mathlib.Topology.List
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack






/-- In virtual dimension `d`, the primary correlator is the pairing of the degree `2d` part
of the external cup product with the evaluation class of the virtual class. -/
theorem primaryCorrelator_eq_pairing (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (d : ℕ)
    (hD : gwVirtualDimension Y n β = d)
    (γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    primaryCorrelator Y n β γ =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
        ((externalCupProduct ℂ n (schemePowerProjTop Y.over n) γ) (2 * d))
        (evaluationCycleClass Y n β d (virtualFundamentalClass Y n β (d : ℤ))) := by
  unfold primaryCorrelator
  dsimp only
  split
  · rename_i m hm
    exfalso
    have h : gwVirtualDimension Y n β = Int.negSucc m := hm
    rw [h] at hD
    have h0 := Int.negSucc_lt_zero m
    rw [hD] at h0
    omega
  · rename_i m hm
    have h : gwVirtualDimension Y n β = (m : ℤ) := hm
    have hmd : m = d := by
      rw [h] at hD
      exact_mod_cast hD
    subst hmd
    have hYnProps := schemePower_projective_integral Y n
    let : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
    let : (schemePower Y.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower Y.over n).hom⟩
    let : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
    have hChow :
        (exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over n).left (m : ℤ)).choose.toAddMonoidHom =
          chowGroupSchemeStackHom ℂ (schemePower Y.over n).left (m : ℤ) :=
      chowGroupSchemeStackHom_eq_of_compat ℂ (schemePower Y.over n).left (m : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over n).left (m : ℤ)).choose_spec
    change mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * m)
        ((externalCupProduct ℂ n (schemePowerProjTop Y.over n) γ) (2 * m)) _ = _
    congr 1
    dsimp only [evaluationCycleClass]
    rw [hChow]





end HodgeAtoms.Stack
