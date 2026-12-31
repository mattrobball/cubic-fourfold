module
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_marks
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- Compare a fixed component evaluation with a marked map on the ordered
model, using the comparison cell for the gluing on every slice object. -/
theorem bigJFixed_cap_mark_eval (Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T)
    [ModObj (T).X Y.over] (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (X : FppfSliceStack S) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let ev := stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i
    ∀ (α : X.val ⟶ A.stack.val)
      (p : StackOver.Hom (OnBase X) A.toStackOver)
      (q : StackOver.Hom (OnBase X) Rep(Y.over)),
    @Iso _ Pseudofunctor.StrongTrans.homCategory p.left
      (StackOver.ofSliceMap X.property.1 A.stack.property.1 X.property.2 A.stack.property.2 α).left →
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩),
      let w := (inclFibre (F := X.val) U.left U.hom).obj x
      let y := (α.app ⟨op U⟩).toFunctor.obj x
      y.obj.of.obj.curve.marking i ≫ y.obj.of.obj.map ≫ pullback.fst _ _ =
        (pt(q,⟨op U.left⟩).obj w).down.as) →
    ∀ V x, (pt(ev,V).obj (pt(p,V).obj x)).down.as = (pt(q,V).obj x).down.as := by
  intro A ev α p q cell h V x
  obtain ⟨g,z,rfl⟩ := exists_inclFibre_obj_eq (F := X.val) x
  let U := Over.mk g
  let y := (α.app ⟨op U⟩).toFunctor.obj z
  let w := (inclFibre (F := X.val) U.left U.hom).obj z
  let b := StackOver.ofSliceMap X.property.1 A.stack.property.1 X.property.2 A.stack.property.2 α
  have hw : (b.left.app ⟨op U.left⟩).toFunctor.obj w =
      (inclFibre (F := A.stack.val) U.left U.hom).obj y := by
    unfold b
    rw [StackOver.ofSliceMap_left]
    exact sliceMap_obj_inclFibre_eq α U.left U.hom z
  refine Eq.trans ?_ ((stableMapMarkedEvaluationOver_of_iso Y T hT n β (𝟙 T) i U _ y
    (eqToIso hw)).trans ((degreeEvaluationOver_left Y n β U i y).trans (h U z)))
  exact Discrete.eq_of_hom ((ev.left.app ⟨op U.left⟩).toFunctor.map
    ((cell.hom.as.app ⟨op U.left⟩).toNatTrans.app w))
end HodgeAtoms
