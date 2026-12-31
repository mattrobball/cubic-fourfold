module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.points_map_mk
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

/-! # Compatibility of points maps with refinement transitions -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Isomorphic objects over the spectrum of a field define the same point. -/
theorem points_mk_eq_of_iso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (hT : IsSpecOfField T) {x y : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    StackPoints.mk (X := X) ⟨T, hT, x⟩ = StackPoints.mk (X := X) ⟨T, hT, y⟩ := by
  rw [StackPoints.mk_eq_mk]
  exact Relation.EqvGen.rel _ _ (StackPoints.rel_iff.mpr
    ⟨T, hT, 𝟙 T, 𝟙 T, ⟨(X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.mapIso e⟩⟩)

end HodgeAtoms.Stack

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- The extension to stacks over the base of a refinement transition of stages. -/
noncomputable def ReparametrizedHomotopyFixedData.stageTransitionOver
    (R : ReparametrizedHomotopyFixedData X A) {k m : TorusReparametrizations T} (a : k ⟶ m) :
    Stack.StackOver.Hom (R.stages.stageOver k) (R.stages.stageOver m) :=
  Classical.choose (Stack.StackOver.ofSlice_map_exists
    (R.stages.diagram.obj ⟨k⟩).property.1 (R.stages.diagram.obj ⟨m⟩).property.1
    (R.stages.diagram.obj ⟨k⟩).property.2 (R.stages.diagram.obj ⟨m⟩).property.2
    ((R.stages.diagram.map ⟨a⟩).hom))

/-- The extended refinement transition is the chosen extension given by
`Stack.StackOver.ofSlice_map_exists`. -/
theorem ReparametrizedHomotopyFixedData.stageTransitionOver_def
    (R : ReparametrizedHomotopyFixedData X A) {k m : TorusReparametrizations T} (a : k ⟶ m) :
    R.stageTransitionOver a =
      Classical.choose (Stack.StackOver.ofSlice_map_exists
        (R.stages.diagram.obj ⟨k⟩).property.1 (R.stages.diagram.obj ⟨m⟩).property.1
        (R.stages.diagram.obj ⟨k⟩).property.2 (R.stages.diagram.obj ⟨m⟩).property.2
        ((R.stages.diagram.map ⟨a⟩).hom)) := by
  rfl

/-- The extended refinement transition sends an object coming from the slice to an object
isomorphic to the slice transition of its slice representative. -/
theorem ReparametrizedHomotopyFixedData.stageTransitionOver_inclFibre_iso
    (R : ReparametrizedHomotopyFixedData X A) {k m : TorusReparametrizations T} (a : k ⟶ m)
    (T' : Scheme.{u}) (g : T' ⟶ S)
    (x : (R.stages.diagram.obj ⟨k⟩).val.obj ⟨op (Over.mk g)⟩) :
    Nonempty (((R.stageTransitionOver a).left.app (.mk (op T'))).toFunctor.obj
        ((inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x) ≅
      (inclFibre (F := (R.stages.diagram.obj ⟨m⟩).val) T' g).obj
        (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) := by
  obtain ⟨e, he⟩ := Classical.choose_spec (Stack.StackOver.ofSlice_map_exists
    (R.stages.diagram.obj ⟨k⟩).property.1 (R.stages.diagram.obj ⟨m⟩).property.1
    (R.stages.diagram.obj ⟨k⟩).property.2 (R.stages.diagram.obj ⟨m⟩).property.2
    ((R.stages.diagram.map ⟨a⟩).hom))
  exact Stack.nonempty_inclFibre_iso_of_comparison
    (R.stages.diagram.obj ⟨k⟩).property.1 (R.stages.diagram.obj ⟨m⟩).property.1
    (R.stages.diagram.obj ⟨k⟩).property.2 (R.stages.diagram.obj ⟨m⟩).property.2
    ((R.stages.diagram.map ⟨a⟩).hom) _ e he T' g x

/-- The extended colimit leg sends an object coming from the slice to an object isomorphic to
the slice leg of its slice representative. -/
theorem ReparametrizedHomotopyFixedData.stageToColimitOver_inclFibre_iso
    (R : ReparametrizedHomotopyFixedData X A) (i : TorusReparametrizations T)
    (T' : Scheme.{u}) (g : T' ⟶ S)
    (x : (R.stages.diagram.obj ⟨i⟩).val.obj ⟨op (Over.mk g)⟩) :
    Nonempty (((R.stageToColimitOver i).left.app (.mk (op T'))).toFunctor.obj
        ((inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) T' g).obj x) ≅
      (inclFibre (F := R.colimit.stackification.stack.val) T' g).obj
        (((R.colimit.cocone.leg i).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) := by
  obtain ⟨c, hc⟩ := Stack.StackOver.ofSliceMap_comparison
    (R.stages.diagram.obj ⟨i⟩).property.1 R.colimit.stackification.stack.property.1
    (R.stages.diagram.obj ⟨i⟩).property.2 R.colimit.stackification.stack.property.2
    (R.colimit.cocone.leg i).hom
  have h := Stack.nonempty_inclFibre_iso_of_comparison
    (R.stages.diagram.obj ⟨i⟩).property.1 R.colimit.stackification.stack.property.1
    (R.stages.diagram.obj ⟨i⟩).property.2 R.colimit.stackification.stack.property.2
    (R.colimit.cocone.leg i).hom _ c hc T' g x
  rwa [← R.stageToColimitOver_def i] at h

/-- The points map of a colimit leg factors through the points map of a refinement transition. -/
theorem ReparametrizedHomotopyFixedData.points_stageTransitionOver_comp
    (R : ReparametrizedHomotopyFixedData X A)
    (hcompare : ∀ (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S)
      (x : (R.stages.diagram.obj ⟨k⟩).val.obj ⟨op V⟩),
      Nonempty (((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj
          (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x) ≅
        ((R.colimit.cocone.leg k).hom.app ⟨op V⟩).toFunctor.obj x))
    {k m : TorusReparametrizations T} (a : k ⟶ m)
    (ξ : Stack.StackPoints (R.stages.stageOver k).X) :
    Classical.choose (Stack.points_map_continuous (R.stageToColimitOver m).left)
        (Classical.choose (Stack.points_map_continuous (R.stageTransitionOver a).left) ξ) =
      Classical.choose (Stack.points_map_continuous (R.stageToColimitOver k).left) ξ := by
  obtain ⟨⟨T', hT', x0⟩, rfl⟩ := Quot.exists_rep
    (show Stack.StackPoints (R.stages.stageOver k).X from ξ)
  obtain ⟨g, x2, rfl⟩ : ∃ (g : T' ⟶ S)
      (x2 : (R.stages.diagram.obj ⟨k⟩).val.obj ⟨op (Over.mk g)⟩),
      x0 = (inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x2 :=
    ⟨_, _, (SliceExtension.mk_eta (F := (R.stages.diagram.obj ⟨k⟩).val) x0).symm⟩
  have hf_t := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageTransitionOver a).left)).2
  have hf_m := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageToColimitOver m).left)).2
  have hf_k := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageToColimitOver k).left)).2
  obtain ⟨c1⟩ := R.stageTransitionOver_inclFibre_iso a T' g x2
  obtain ⟨c2⟩ := R.stageToColimitOver_inclFibre_iso m T' g
    (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj x2)
  obtain ⟨c3⟩ := hcompare k m a (Over.mk g) x2
  obtain ⟨c4⟩ := R.stageToColimitOver_inclFibre_iso k T' g x2
  have hiso : ((R.stageToColimitOver m).left.app (.mk (op T'))).toFunctor.obj
        (((R.stageTransitionOver a).left.app (.mk (op T'))).toFunctor.obj
          ((inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x2)) ≅
      ((R.stageToColimitOver k).left.app (.mk (op T'))).toFunctor.obj
        ((inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x2) :=
    ((R.stageToColimitOver m).left.app (.mk (op T'))).toFunctor.mapIso c1 ≪≫ c2 ≪≫
      (inclFibre (F := R.colimit.stackification.stack.val) T' g).mapIso c3 ≪≫ c4.symm
  have e1 := Stack.points_map_apply_mk (R.stageTransitionOver a).left _ hf_t T' hT'
    ((inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x2)
  have e2 := Stack.points_map_apply_mk (R.stageToColimitOver m).left _ hf_m T' hT'
    (((R.stageTransitionOver a).left.app (.mk (op T'))).toFunctor.obj
      ((inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x2))
  have e3 := Stack.points_map_apply_mk (R.stageToColimitOver k).left _ hf_k T' hT'
    ((inclFibre (F := (R.stages.diagram.obj ⟨k⟩).val) T' g).obj x2)
  exact (congrArg _ ((congrArg _ (StackPoints.mk_eq_quot_mk _).symm).trans e1)).trans
    (e2.trans ((Stack.points_mk_eq_of_iso hT' hiso).trans
      (e3.symm.trans (congrArg _ (StackPoints.mk_eq_quot_mk _)))))

end HodgeAtoms
