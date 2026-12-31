module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The fixed-class rational descendant correlator vanishes when the stable-map stack has no
points: the descendant evaluation cycle is the pushforward of a Chow class on that stack, hence
zero, and the cycle class and Kronecker pairing of zero are zero. -/
@[blueprint "HodgeAtoms.descendantCorrelators_fst_eq_zero_of_isEmpty"]
theorem descendantCorrelators_fst_eq_zero_of_isEmpty
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (h : IsEmpty (Stack.StackPoints (Stack.stableMapDMRealization Y n β).X)) :
    (descendantCorrelators Y n b).1 β α = 0 := by
  classical
  by_cases hneg : descendantCycleDim Y n b β < 0
  · exact descendantCorrelators_one_apply_neg Y n b β α hneg
  · have hnonneg : 0 ≤ descendantCycleDim Y n b β := le_of_not_gt hneg
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [descendantCorrelators_one_apply_ofNat Y n b β α k hk]
    have hcycle : descendantEvaluationCycle Y n β b = 0 := by
      unfold descendantEvaluationCycle
      dsimp only
      have hSub : ∀ m : ℤ,
          Subsingleton (Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) :=
        fun m => @Stack.rationalChowGroup_subsingleton_of_isEmpty _ m h
      have hz : ∀ {m : ℤ}
          (x : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X m), x = 0 :=
        fun {m} x => @Subsingleton.elim _ (hSub m) x 0
      simp only [hz, map_zero]
    have hYnProps := schemePower_projective_integral Y n
    letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
    letI : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
    letI : IsProjective (schemePower Y.over n).hom := hYnProps.2.2.1
    letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      hYnProps.2.2.2.1
    have hcast : ∀ (z : ℤ) (m : ℕ) (hz : z = (m : ℤ))
        (t : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup
          (schemePower Y.over n).left z)),
        cast (congrArg (fun w : ℤ => ↥(show ModuleCat ℚ from match w with
            | .ofNat mm => AlgebraicTopology.Singular.Homology ℚ
                (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * mm)
            | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) hz)
          (projectiveCycleClass (schemePower Y.over n) z t) =
        projectiveCycleClass (schemePower Y.over n) (m : ℤ)
          (cast (congrArg (fun w : ℤ => TensorProduct ℤ ℚ
            (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left w)) hz) t) := by
      intro z m hz t
      subst hz
      rfl
    have heval : ∀ (z : ℤ) (m : ℕ) (hz : z = (m : ℤ))
        (t : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup
          (schemePower Y.over n).left z)),
        t = 0 →
        cast (congrArg (fun w : ℤ => TensorProduct ℤ ℚ
          (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left w)) hz) t = 0 := by
      intro z m hz t ht
      subst hz
      simpa using ht
    have hclass : descendantCycleClass Y n b β k hk = 0 := by
      unfold descendantCycleClass
      dsimp only
      have hmain := hcast (descendantCycleDim Y n b β) k hk
        (descendantEvaluationCycle Y n β b)
      rw [heval (descendantCycleDim Y n b β) k hk _ hcycle, map_zero] at hmain
      exact hmain
    rw [hclass]
    simp

end HodgeAtoms
