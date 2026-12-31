module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stack_slice
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.isom_over
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.represented_labels
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_evaluation_faithful
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge HodgeAtoms.Nodes.«def».stack_layer.slice_extension
universe u

/-- A homotopy fixed object over `b` whose evaluation is the inclusion of a point `x` of
the slice stack lifts to a point of the reparametrized fixed stack over `b` whose image
under the forgetful map to the original stack is isomorphic to the slice point `x`. -/
theorem exists_fixed_point_over_evaluation {S : Scheme.{u}} {T : Grp (Over S)}
    [IsFiltered (TorusReparametrizations T)] {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) (i : TorusReparametrizations T)
    {U : Scheme.{u}} (b : U ⟶ S) (y : HomotopyFixedFiber i.overTarget A (Over.mk b))
    (x : X.val.obj ⟨op (Over.mk b)⟩)
    (h : (HomotopyFixedFiber.evaluate i.overTarget A (Over.mk b)).obj y =
      (actionFiberInclusion A (Over.mk b)).obj x) :
    ∃ z : R.stackOver.X.toSchPseudofunctor.obj ⟨op U⟩,
      Nonempty ((R.toOriginalOver.left.app ⟨op U⟩).toFunctor.obj z ≅
        (show (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op U⟩
          from SliceExtension.mk (F := X.val) b x)) := by
  let _ : (HomotopyFixedFiber.evaluate i.overTarget A (Over.mk b)).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 (Over.mk b)
  let _ : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A (Over.mk b)) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A (Over.mk b))
  let Y := R.stages.diagram.obj ⟨i⟩
  let yStage : Y.val.obj ⟨op (Over.mk b)⟩ :=
    (eqToHom (R.stages.fiber_eq i (Over.mk b)).symm).toFunctor.obj
      ((ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A (Over.mk b))).functor.obj y)
  have hStageEval : ((R.stages.forget.leg i).hom.app ⟨op (Over.mk b)⟩).toFunctor.obj yStage = x := by
    apply actionFiberInclusion_obj_injective A (Over.mk b)
    have hev := Functor.congr_obj (R.stages.evaluate i (Over.mk b))
      ((ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A (Over.mk b))).functor.obj y)
    exact hev.trans h
  let L := R.colimit.stackification.stack
  let ℓ : L.val.obj ⟨op (Over.mk b)⟩ :=
    ((R.colimit.cocone.leg i).hom.app ⟨op (Over.mk b)⟩).toFunctor.obj yStage
  let zStage : (R.stages.stageOver i).X.toSchPseudofunctor.obj ⟨op U⟩ :=
    (inclFibre (F := Y.val) U b).obj yStage
  refine ⟨((R.stageToColimitOver i).left.app ⟨op U⟩).toFunctor.obj zStage, ?_⟩
  obtain ⟨iso1⟩ := R.stageToColimitOver_inclFibre_iso i U b yStage
  obtain ⟨eCan, heCan⟩ := Stack.StackOver.ofSliceMap_comparison
    L.property.1 X.property.1 L.property.2 X.property.2 R.toOriginal.hom
  obtain ⟨iso2can⟩ := Stack.nonempty_inclFibre_iso_of_comparison
    L.property.1 X.property.1 L.property.2 X.property.2 R.toOriginal.hom
    (Stack.StackOver.ofSliceMap L.property.1 X.property.1 L.property.2 X.property.2 R.toOriginal.hom)
    eCan heCan U b ℓ
  obtain ⟨eOrig⟩ := R.toOriginalOver_iso
  let mOrig : ((R.toOriginalOver.left.app ⟨op U⟩).toFunctor.obj ((inclFibre (F := L.val) U b).obj ℓ)) ⟶
      (((Stack.StackOver.ofSliceMap L.property.1 X.property.1 L.property.2 X.property.2
          R.toOriginal.hom).left.app ⟨op U⟩).toFunctor.obj ((inclFibre (F := L.val) U b).obj ℓ)) :=
    (eOrig.inv.as.app ⟨op U⟩).toNatTrans.app ((inclFibre (F := L.val) U b).obj ℓ)
  have hIsoOrig : IsIso mOrig := by
    have : IsGroupoid ((Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj
        ⟨op U⟩) := sliceExtension_isGroupoid X.property.1 U
    exact IsGroupoid.all_isIso mOrig
  obtain ⟨eCompat, -⟩ := R.compatible
  let mCompat := ((eCompat i).hom.hom.as.app ⟨op (Over.mk b)⟩).toNatTrans.app yStage
  have mCompat' : ((R.toOriginal.hom.app ⟨op (Over.mk b)⟩).toFunctor.obj ℓ) ⟶ x := by
    rw [← hStageEval]
    exact mCompat
  have hIsoCompat : IsIso mCompat' := by
    have : IsGroupoid (X.val.obj ⟨op (Over.mk b)⟩) := X.property.1 _
    exact IsGroupoid.all_isIso mCompat'
  let iso3 := (inclFibre (F := X.val) U b).mapIso (asIso mCompat')
  exact ⟨(R.toOriginalOver.left.app ⟨op U⟩).toFunctor.mapIso iso1 ≪≫
    (asIso mOrig ≪≫ iso2can) ≪≫ iso3⟩

end HodgeAtoms.Stack
