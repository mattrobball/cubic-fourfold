module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The reassociation equality between the two ways of composing universe transports,
shared by the proof of `stableMapLabelledCurveForgetting`. -/
theorem stableMapLabelledCurveForgetting_ha (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (n : ℕ) :
    ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.comp (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).comp catULift.{1} =
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.comp ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).comp catULift.{1}) := by
  generalize hπ : (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor = π
  simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
  constructor
  · rfl
  · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
      simp [PrelaxFunctor.map₂Iso] <;> rfl

end HodgeAtoms
