module
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_mark_eval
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

/-- The value at a mark of the arm projected from a tower is computed
by the actual marked evaluation over the reparametrized arm stack. -/
theorem bigJFixed_cap_slice_value (Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T)
    [ModObj (T).X Y.over] (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (j : Fin n) (X : FppfSliceStack S) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let ev := stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j
    ∀ (p : StackOver.Hom (OnBase X) A.toStackOver)
      (U : Over S) (x : X.val.obj ⟨op U⟩),
    let y := ((sliceMapOfStackOverHom (F := X) (H := A.stack) p).app ⟨op U⟩).toFunctor.obj x
    let w := (inclFibre (F := X.val) U.left U.hom).obj x
    y.obj.of.obj.curve.marking j ≫ y.obj.of.obj.map ≫ pullback.fst _ _ =
      (pt(ev,⟨op U.left⟩).obj (pt(p,⟨op U.left⟩).obj w)).down.as := by
  intro A ev p U x y w
  have e : (p.left.app ⟨op U.left⟩).toFunctor.obj w =
      (inclFibre (F := A.stack.val) U.left U.hom).obj y := by
    rw [← sliceMapExtension_app (F := X) (H := A.stack) p U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq
      (sliceMapOfStackOverHom (F := X) (H := A.stack) p) U.left U.hom) x
  exact ((stableMapMarkedEvaluationOver_of_iso Y T hT n β (𝟙 T) j U _ y
    (eqToIso e)).trans (degreeEvaluationOver_left Y n β U j y)).symm
end HodgeAtoms
