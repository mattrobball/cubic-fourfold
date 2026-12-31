module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seidel_point_stage
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct_evaluation_equivariant
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))

theorem seidelLabelEvaluation :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let U := Over.mk (𝟙 S)
    ∀ (x : X.stack.val.obj ⟨op U⟩) (g : U ⟶ (T).X),
    let y := (actionFiberInclusion X.action U).obj x
    let b := singleObjSectionLabel (P := yonedaGrp.obj T) (op U) g
    let z := (X.action.action.map b.toLoc).toFunctor.obj y.fiber
    ∀ m : Fin n, (degreeEvaluationOver Y n β U m z).left =
      (degreeEvaluationOver Y n β U m x).left ≫
        ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ g) • (𝟙 Y.over)).left := by
  intro X U x g y b z m
  let G := yonedaGrp.obj T
  let q := G.singleObjSection.toFunctor.obj (op U)
  let ρ := yonedaGrp.map (𝟙 T)
  let b' := (Grothendieck.map
    (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map b
  have hb : G.singleObjFiber b' = g := by
    have h := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
      (F := G) (F' := G) (𝟭 (Over S)ᵒᵖ) (show (𝟭 (Over S)ᵒᵖ) ⋙ G ⟶ G from ρ) b
    refine h.trans ?_
    change (ρ.app q.base).hom ((𝟭 (Over S)ᵒᵖ ⋙ G).singleObjFiber b) = g
    rw [show ρ = 𝟙 G from yonedaGrp.map_id _, CategoryTheory.Functor.singleObjFiber_def]
    rfl
  let ξ := (X.stack.val.map (𝟙 U).op.toLoc).toFunctor.obj x
  have he := degreeStableMapAct_evaluation_equivariant Y T hT n β U (G.singleObjFiber b') m ξ
  let d := degreeEvaluationOver Y n β U m ξ
  let g₁ : U ⟶ (T).X := G.singleObjFiber b'
  have hz : (degreeEvaluationOver Y n β U m z).left =
      (g₁ • d).left := he
  have hd : d = degreeEvaluationOver Y n β U m x := by
    apply Over.OverMorphism.ext
    let ev := (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m).left
    let J := inclFibre (F := X.stack.val) U.left U.hom
    have h (u : X.stack.val.obj ⟨op U⟩) :
        ((ev.app ⟨op U.left⟩).toFunctor.obj (J.obj u)).down.as =
          (degreeEvaluationOver Y n β U m u).left :=
      congrArg (fun a : ULift.{1} (Discrete (U.left ⟶ Y.scheme)) => a.down.as)
        (eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β (𝟙 T) m U u))
    exact (h ξ).symm.trans ((hom_eq (yoneda.obj Y.scheme) ((ev.app ⟨op U.left⟩).toFunctor.map
      (J.map ((X.stack.val.mapId ⟨op U⟩).hom.toNatTrans.app x)))).trans (h x))
  rw [hz, show g₁ = g from hb, ← hd]
  change _ = (d ≫ ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ g) • (𝟙 Y.over))).left
  rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc]
  have hu : d ≫ SemiCartesianMonoidalCategory.toUnit Y.over = 𝟙 U := by
    apply Over.OverMorphism.ext
    simp [Over.toUnit_left, U]
  rw [hu,Category.id_comp]
end HodgeAtoms
