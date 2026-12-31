module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

/-- An object of the stack of stable maps isomorphic to a stable map over a scheme `U` has the
marked values of that map. -/
@[blueprint "HodgeAtoms.stableMapMarkedEvaluationOver_of_iso"]
theorem stableMapMarkedEvaluationOver_of_iso (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : GTor(r) ⟶ T) (j : Fin n) (U : Over S)
    (y : ((stableMapEquivariantChowStack Y T hT n β ρ).toStackOver.X.toSchPseudofunctor.obj
      ⟨op U.left⟩ : Type _))
    (x : (stableMapEquivariantChowStack Y T hT n β ρ).stack.val.obj ⟨op U⟩)
    (i : y ≅ (inclFibre (F := (stableMapEquivariantChowStack Y T hT n β ρ).stack.val)
      U.left U.hom).obj x) :
    (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op U.left⟩).toFunctor.obj y).down.as =
      (degreeEvaluationOver Y n β U j x).left := by
  have h := eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β ρ j U x)
  let G := ((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op U.left⟩).toFunctor
  have h' := Discrete.eq_of_hom (show (G.obj y).down ⟶ (G.obj ((inclFibre
    (F := (stableMapEquivariantChowStack Y T hT n β ρ).stack.val) U.left U.hom).obj x)).down from
      G.map i.hom)
  exact h'.trans (congrArg (fun q : ULift.{1} (Discrete (U.left ⟶ Y.scheme)) => q.down.as) h)

end HodgeAtoms
