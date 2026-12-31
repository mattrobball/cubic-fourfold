module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Every family of marked curves over a scheme over `S` comes from the small stack of marked curves. -/
theorem markedCurveStackLiftToFamilies_essSurj (n : ℕ) (S : Scheme.{0}) :
    ∀ t, ((markedCurveStackLiftToFamilies n S).app t).toFunctor.EssSurj := by
  intro t
  dsimp only [markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesApp,
    Functor.toCatHom_toFunctor]
  have : (ULiftHom.down (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ULiftHom.equiv (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  have : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ShrinkHoms.equivalence ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  exact Functor.essSurj_comp _ _

/-- The map which sends a stable map to the fibres of `p : Y ⟶ B` to its marked curve, as a map to the stack
of prestable curves over schemes over `B`. -/
theorem exists_stableMap_to_prestableCurve {B Y : Scheme.{0}} (p : Y ⟶ B) (n : ℕ) :
    ∃ pc : stableMapSlicePseudofunctor p n ⟶ prestableCurveStack n B,
      Nonempty (liftStrongTrans.{1} pc ≫ markedCurveStackLiftToFamilies n B ≅
        (show (stableMapSlicePseudofunctor p n).comp catULift.{1} ⟶ _ from
          forgetfulMorphism p n)) := by
  obtain ⟨ζ, ⟨e⟩⟩ := exists_strongTrans_lift_of_fullyFaithful.{1, 1, 0, 1}
    (show (stableMapSlicePseudofunctor p n).comp catULift.{1} ⟶ _ from forgetfulMorphism p n)
    (markedCurveStackLiftToFamilies n B)
    (fun X => by
      have := markedCurveStackLiftToFamilies_full n B X
      have := markedCurveStackLiftToFamilies_faithful n B X
      exact Functor.FullyFaithful.ofFullyFaithful _)
    (fun X _ => (markedCurveStackLiftToFamilies_essSurj n B X).mem_essImage _)
  exact ⟨unliftStrongTrans.{1} ζ,
    ⟨whiskerRightIso (liftUnliftStrongTransIso ζ).symm (markedCurveStackLiftToFamilies n B) ≪≫ e⟩⟩

end HodgeAtoms.Stack
