module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
public import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_stack_map_to_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Evaluation after a stack projection is evaluation of the family
obtained by restricting that projection to the slice. -/
theorem bigJFixed_slice_evaluation (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (j : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A : FppfSliceStack S := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
    let a := (sliceStackMapToScheme (X := A) (V := Y.over)
      (stableMapSliceMarkedEvaluation Y n β j)).val
    ∀ (X : FppfSliceStack S) (p : StackOver.Hom (OnBase X) (OnBase A))
      (U : Over S) (x : X.val.obj ⟨op U⟩),
    let y := ((sliceMapOfStackOverHom (F := X) (H := A) p).app ⟨op U⟩).toFunctor.obj x
    let w := (inclFibre (F := X.val) U.left U.hom).obj x
    HEq ((a.left.app ⟨op U.left⟩).toFunctor.obj ((p.left.app ⟨op U.left⟩).toFunctor.obj w))
      (ULift.up (Discrete.mk (y.obj.of.obj.curve.marking j ≫ y.obj.of.obj.map ≫
        pullback.fst Y.structureMap U.hom)) : ULift.{1} (Discrete (U.left ⟶ Y.scheme))) := by
  intro A a X p U x y w
  have e : (p.left.app ⟨op U.left⟩).toFunctor.obj w =
      (inclFibre (F := A.val) U.left U.hom).obj y := by
    rw [← sliceMapExtension_app (F := X) (H := A) p U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq
      (sliceMapOfStackOverHom (F := X) (H := A) p) U.left U.hom) x
  rw [e]
  have h := (sliceStackMapToScheme (X := A) (V := Y.over)
    (stableMapSliceMarkedEvaluation Y n β j)).property U y
  rw [← degreeEvaluationOver_left Y n β U j y]
  refine heq_of_eq ((eq_of_heq h).trans ?_)
  exact congrArg (fun f : U ⟶ Y.over => ULift.up (Discrete.mk f.left))
    (stableMapSliceMarkedEvaluation_obj Y n β j U y)
end HodgeAtoms
