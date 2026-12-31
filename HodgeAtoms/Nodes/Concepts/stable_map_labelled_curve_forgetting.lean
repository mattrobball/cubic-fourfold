module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.concrete_eqs
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.lift

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Forget the target of an equivariant stable map. On every labelled base
change the comparison of curves is exactly the ordinary pullback comparison. -/
@[blueprint "stable_map_labelled_curve_forgetting"]
theorem stableMapLabelledCurveForgetting (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    let B := trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let ordinary := degreeForgetfulMorphism Y n β
    ∃! d : A.action ⟶ B.action,
      have ha : (π.comp (prestableCurveStack n S)).comp catULift.{1} =
          π.comp ((prestableCurveStack n S).comp catULift.{1}) := by
        simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
        constructor
        · rfl
        · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
            simp [PrelaxFunctor.map₂Iso] <;> rfl
      let reassoc := eqToHom ha
      let lifted := liftStrongTrans.{1} d ≫ reassoc ≫ π.whiskerLeft (markedCurveStackLiftToFamilies n S)
      (∀ a, (lifted.app a).toFunctor ≍ (ordinary.app ⟨a.as.base⟩).toFunctor) ∧
      ∀ {a b} (f : a ⟶ b) (ξ : (A.action.comp (catULift.{1})).obj a),
        (lifted.naturality f).hom.toNatTrans.app ξ ≍
          (ordinary.naturality (π.map f)).hom.toNatTrans.app ξ := by
  intro S A B π ordinary
  extract_lets +onlyGivenNames ha reassoc
  -- Keep the comparison fixed while applying uniqueness on all labelled arrows.
  generalize hL : (CategoryStruct.comp
      (X := B.action.comp catULift.{1})
      (Y := π.comp ((prestableCurveStack n S).comp catULift.{1}))
      (Z := π.comp ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)))
      reassoc (π.whiskerLeft (markedCurveStackLiftToFamilies n S))) = L
  exact stableMapLabelledCurveForgetting_lift Y T hT n β
    (prestableCurveStack n S)
    ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (markedCurveStackLiftToFamilies n S)
    ordinary
    (stableMapLabelledCurveForgettingWitness Y T hT n β)
    (stableMapLabelledCurveForgetting_ingredients_folded Y T hT n β)
    L hL.symm

end HodgeAtoms
