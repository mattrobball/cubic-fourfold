module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.associated_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.source.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.fiber.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.source.api
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import all HodgeAtoms.Nodes.def.stack_layer.marked_curve_families
import all HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack
import all TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed


attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget actionQuotientUnderlyingTestMarking

/-- The labelled forgetting of the target preserves the actual marked
source family, including the map of curves of every labelled arrow. -/
theorem verticalLabelledForgetting (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over)) (hT : IsSplitTorusOver T1) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    ∀ (hZ : (∀ V, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩)) ∧
      (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)),
    VerticalSourceModels W n b hP hX hZ (stableMapLabelledCurveForgettingWitness W T1 hT n b) := by
  intro P A hP hX hZ
  let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
  let Z : FppfSliceStack S := ⟨prestableCurveStack n S,hZ⟩
  let act := restrictMarkedMapCoherentAction A n P hP
  let c := stableMapLabelledCurveForgettingWitness W T1 hT n b
  unfold VerticalSourceModels
  refine ⟨fun x => Iso.refl _, ?_, ?_, ?_⟩
  · intro x; exact Category.id_comp _
  · intro x j; exact Category.comp_id _
  intro x y g
  rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  have hg := eq_of_heq (verticalLabelArrowFiber T1 (X := X) (Z := Z) act c g)
  refine Eq.trans ?_ (congrArg (fun k => Stack.markedCurveTotalMap
    ((coGrothendieckPrecomp (Over.forget S) (markedCurveStack n)).map k)) hg.symm)
  rw [Stack.markedCurveTotalMap_def]
  dsimp only [coGrothendieckPrecomp]
  simp only [c, stableMapLabelledCurveForgettingWitness, stableMapLabelledCurveForgettingApp,
    stableMapLabelledCurveForgettingNaturality, MarkedCurveSections.familyHom,
    Functor.toCatHom_toFunctor, Functor.comp_map, CategoryTheory.Functor.map_comp]
  with_unfolding_all erw [shrinkHoms_inverse_map_functor_map, shrinkHoms_inverse_map_functor_map]
  change yoneda.map (g.fiber.hom.iso.hom.hom.curve.hom ≫
    Limits.pullback.fst y.fiber.obj.of.obj.curve.toBase g.base.unop.base.unop.left) =
      (yoneda.map g.fiber.hom.iso.hom.hom.curve.hom ≫
      (Limits.PreservesPullback.iso yoneda y.fiber.obj.of.obj.curve.toBase
        g.base.unop.base.unop.left).hom) ≫ Limits.pullback.fst (yoneda.map y.fiber.obj.of.obj.curve.toBase) (yoneda.map g.base.unop.base.unop.left)
  rw [Category.assoc, Limits.PreservesPullback.iso_hom_fst, yoneda.map_comp]

end HodgeAtoms
