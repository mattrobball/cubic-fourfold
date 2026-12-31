module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.degree_zero_three_point_equiv.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

theorem bigJFixed_stage_family {S : Scheme.{0}} (G : Grp (Over S))
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Y : Over S) [ModObj G.X Y]
    (e : A.action ⟶ (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor')
    (he : ∀ a, (e.app a).toFunctor.IsEquivalence)
    (R : Over S) (y : R ⟶ Y)
    (hy : ∀ (L : Over S) (r : L ⟶ R) (g : L ⟶ G.X), g • (r ≫ y) = r ≫ y)
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations G) :
    ∃ w : (D.diagram.obj ⟨i⟩).val.obj ⟨op R⟩,
      let x := ((D.forget.leg i).hom.app ⟨op R⟩).toFunctor.obj w
      let u : LocallyDiscrete (Over S)ᵒᵖ := ⟨op R⟩
      let h := congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj u)
        A.restrict.symm
      let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op R)
      ((e.app ⟨q⟩).toFunctor.obj ((eqToHom h).toFunctor.obj x)).down.as = y := by
  obtain ⟨w,hw⟩ := bigJFixed_fixed_lift G i.overTarget A Y e he R y hy
  let _ : (HomotopyFixedFiber.evaluate i.overTarget A R).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 R
  let _ : LocallySmall.{0} (HomotopyFixedFiber i.overTarget A R) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A R)
  let v := (ShrinkHoms.equivalence.{0} (HomotopyFixedFiber i.overTarget A R)).functor.obj w
  refine ⟨(eqToHom (D.fiber_eq i R).symm).toFunctor.obj v, ?_⟩
  intro x u h q
  have hv := Functor.congr_obj (D.evaluate i R) v
  have hz := (congrArg (Pseudofunctor.Grothendieck.map e).obj hv).trans hw
  have heq : ∀ a b : R ⟶ Y,
      (⟨q,⟨⟨a⟩⟩⟩ : (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor'.Grothendieck)
        = ⟨q,⟨⟨b⟩⟩⟩ → a = b := by
    intro a b hab
    cases hab
    rfl
  exact heq _ _ hz

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem bigJFixed_constant_stage (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (R : Over S) (y : R ⟶ Y.over)
    (hy : ∀ (L : Over S) (r : L ⟶ R) (g : L ⟶ (T).X), g • (r ≫ y) = r ≫ y) :
    letI := degreeStableMapProperty_isClosed Y 3 0
    let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
    ∀ (D : TorusFixedDiagram X.stack X.action) (i : TorusReparametrizations T),
    ∃ w : (D.diagram.obj ⟨i⟩).val.obj ⟨op R⟩,
      degreeEvaluationOver Y 3 0 R 0 (((D.forget.leg i).hom.app ⟨op R⟩).toFunctor.obj w) = y := by
  let _ := degreeStableMapProperty_isClosed Y 3 0
  intro X
  let A := degreeStableMapCoherentAction Y T hT 3 0
  let Q := fun B : CoherentGroupPresheafAction (yonedaGrp.obj T) X.stack.val =>
    ∀ (D : TorusFixedDiagram X.stack B) (i : TorusReparametrizations T),
    ∃ w : (D.diagram.obj ⟨i⟩).val.obj ⟨op R⟩,
      degreeEvaluationOver Y 3 0 R 0 (((D.forget.leg i).hom.app ⟨op R⟩).toFunctor.obj w) = y
  change Q (A.restrictGroup (yonedaGrp.map (𝟙 T)))
  rw [CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id]
  intro D i
  let ev := (stableMapLabelledEvaluation Y T hT 3 0 0).choose
  have he (a) : (ev.app a).toFunctor.IsEquivalence := by
    let U : Over S := a.as.base.unop
    let u : LocallyDiscrete (Over S)ᵒᵖ := ⟨op U⟩
    let h := congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj u)
      A.restrict.symm
    have castEquiv {B D : Cat.{0, 1}} (h : B = D) : (eqToHom h).toFunctor.IsEquivalence := by
      subst h
      exact (inferInstance : (𝟭 B).IsEquivalence)
    have := castEquiv h
    have : ((eqToHom h).toFunctor ⋙ (ev.app a).toFunctor).IsEquivalence :=
      degreeZero_threePoint_evaluation_isEquivalence Y U 0 _
        ((stableMapLabelledEvaluation Y T hT 3 0 0).choose_spec.1 U)
    exact Functor.isEquivalence_of_comp_left (eqToHom h).toFunctor (ev.app a).toFunctor
  obtain ⟨w,hw⟩ := bigJFixed_stage_family T X.stack A Y.over ev he R y hy D i
  exact ⟨w, ((stableMapLabelledEvaluation Y T hT 3 0 0).choose_spec.1 R _).symm.trans hw⟩

end HodgeAtoms
