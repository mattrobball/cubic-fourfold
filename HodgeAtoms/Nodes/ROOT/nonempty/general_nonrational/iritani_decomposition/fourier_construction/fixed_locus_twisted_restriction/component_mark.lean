module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Evaluation through a fixed component on a slice object computes
the marking of the family given by its equivariant inclusion. -/
theorem bigJFixed_component_mark (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      (U : Over S) (z : I.stack.val.obj ⟨op U⟩) (j : Fin n),
    let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let a := (I.equivariant.app ⟨q⟩).toFunctor.obj z
    let w := (inclFibre (F := I.stack.val) U.left U.hom).obj z
    let f := I.component.left.vcomp (ev.left.vcomp (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j).left)
    ((f.app ⟨op U.left⟩).toFunctor.obj w).down.as =
      a.obj.of.obj.curve.marking j ≫ a.obj.of.obj.map ≫ Limits.pullback.fst _ _ := by
  intro X L ev c I U z j q a w f
  let E := (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j).left
  obtain ⟨h⟩ := fixedComponent_evaluation_hom X ev I (W := schemeStack Y.scheme) E U.left U.hom z a HEq.rfl
  let v := (inclFibre (F := X.stack.val) U.left U.hom).obj a
  have e := Discrete.eq_of_hom (show ((E.app ⟨op U.left⟩).toFunctor.obj v).down ⟶
    ((f.app ⟨op U.left⟩).toFunctor.obj w).down from h)
  have ha := eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β (𝟙 T) j U a)
  exact e.symm.trans
    ((congrArg (fun t : ULift.{1} (Discrete (U.left ⟶ Y.scheme)) => t.down.as) ha).trans
      (degreeEvaluationOver_left Y n β U j a))
end HodgeAtoms
