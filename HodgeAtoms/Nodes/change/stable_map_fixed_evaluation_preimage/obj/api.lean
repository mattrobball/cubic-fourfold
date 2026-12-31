module

public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

/-- On slice objects, the extended marked evaluation is the actual evaluation
of the family at the marking. -/
theorem stableMapMarkedEvaluationOver_obj (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : GTor(r) ⟶ T) (j : Fin n) (U : Over S)
    (x : (stableMapEquivariantChowStack Y T hT n β ρ).stack.val.obj ⟨op U⟩) :
    HEq (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op U.left⟩).toFunctor.obj
        ((inclFibre (F := (stableMapEquivariantChowStack Y T hT n β ρ).stack.val)
          U.left U.hom).obj x))
      (ULift.up (Discrete.mk (degreeEvaluationOver Y n β U j x).left) :
        ULift.{1} (Discrete (U.left ⟶ Y.scheme))) := by
  have h := (sliceStackMapToScheme (stableMapSliceMarkedEvaluation Y n β j)).property U x
  refine heq_of_eq ((eq_of_heq h).trans ?_)
  exact congrArg (fun f : U ⟶ Y.over => ULift.up (Discrete.mk f.left))
    (stableMapSliceMarkedEvaluation_obj Y n β j U x)

end HodgeAtoms
