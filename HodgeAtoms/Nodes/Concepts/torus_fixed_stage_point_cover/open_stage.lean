module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.open_refinement
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.points_map_mk
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

/-! # Openness of the range of a stage points map -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- The range of the points map of a colimit leg is open. -/
theorem ReparametrizedHomotopyFixedData.stageToColimitOver_points_range_isOpen
    (R : ReparametrizedHomotopyFixedData X A)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩))))
    (hpw : ∀ (W : Over S) (q : R.colimit.pointwise.obj ⟨op W⟩),
      ∃ (j : TorusReparametrizations T)
        (x : (R.stages.diagram.obj ⟨j⟩).val.obj ⟨op W⟩),
        Nonempty (((R.colimit.pointwiseCocone.leg j).app ⟨op W⟩).toFunctor.obj x ≅ q))
    (hl : ∀ k, (R.colimit.cocone.leg k).hom =
      R.colimit.pointwiseCocone.leg k ≫ R.colimit.stackification.η)
    (hcompare : ∀ (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S)
      (x : (R.stages.diagram.obj ⟨k⟩).val.obj ⟨op V⟩),
      Nonempty (((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj
          (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x) ≅
        ((R.colimit.cocone.leg k).hom.app ⟨op V⟩).toFunctor.obj x))
    (hff : ∀ (m : TorusReparametrizations T) (V : Over S),
      ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.Full ∧
        ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.Faithful)
    (i : TorusReparametrizations T) :
    @IsOpen _ (Stack.StackPoints.instTopologicalSpace R.stackOver.X)
      (Set.range (Classical.choose
        (Stack.points_map_continuous (R.stageToColimitOver i).left))) := by
  classical
  have hmap : ∀ {Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z)
      (W : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack W) Y) (w : W),
      Classical.choose (Stack.points_map_continuous φ) (Stack.StackPoints.ofScheme t w) =
        Stack.StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t φ) w := by
    intro Y Z φ W t w
    have hf := (Classical.choose_spec (Stack.points_map_continuous φ)).2 W t w
    exact (congrArg _ (Stack.dmFiniteTypeProperStacks_pointOfScheme t w).symm).trans
      (hf.trans (Stack.dmFiniteTypeProperStacks_pointOfScheme _ w))
  rw [Stack.StackPoints.isOpen_iff_ofScheme]
  intro U p
  rw [isOpen_iff_forall_mem_open]
  intro u0 hu0
  obtain ⟨ξi, hξi⟩ := hu0
  obtain ⟨V, g, hflat, hlfp, v0, hv0, j, q, hq, gj, xj, ⟨cq⟩⟩ :=
    R.exists_stage_chart hpw hl p u0
  set m := IsFiltered.max i j with hmdef
  set a : i ⟶ m := IsFiltered.leftToMax i j with hadef
  set b : j ⟶ m := IsFiltered.rightToMax i j with hbdef
  have hf_a := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageTransitionOver a).left)).2
  have hf_m := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageToColimitOver m).left)).2
  have hsV : IsSpecOfField (Spec (V.residueField v0)) :=
    ⟨V.residueField v0, Field.toIsField _, ⟨Iso.refl _⟩⟩
  have hvN : Stack.StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left) v0 ∈
      Set.range (Classical.choose
        (Stack.points_map_continuous (R.stageTransitionOver a).left)) := by
    obtain ⟨⟨Ti, hTi, xi0⟩, rfl⟩ := Quot.exists_rep
      (show Stack.StackPoints (R.stages.stageOver i).X from ξi)
    obtain ⟨gTi, xi2, rfl⟩ : ∃ (gTi : Ti ⟶ S)
        (xi2 : (R.stages.diagram.obj ⟨i⟩).val.obj ⟨op (Over.mk gTi)⟩),
        xi0 = (inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2 :=
      ⟨_, _, (SliceExtension.mk_eta (F := (R.stages.diagram.obj ⟨i⟩).val) xi0).symm⟩
    have eR : Classical.choose (Stack.points_map_continuous (R.stageToColimitOver m).left)
          (Stack.StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left) v0) =
        Stack.StackPoints.ofScheme p u0 :=
      (congrArg _ (hmap (R.stageTransitionOver b).left V q v0).symm).trans
        ((R.points_stageTransitionOver_comp hcompare b _).trans
          ((hmap (R.stageToColimitOver j).left V q v0).trans
            ((hq v0).trans ((Stack.ofScheme_schemeStackMap_comp g p v0).trans
              (congrArg _ hv0)))))
    have hEq : Classical.choose (Stack.points_map_continuous (R.stageToColimitOver m).left)
          (Classical.choose (Stack.points_map_continuous (R.stageTransitionOver a).left)
            (StackPoints.mk ⟨Ti, hTi,
              (inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2⟩)) =
        Classical.choose (Stack.points_map_continuous (R.stageToColimitOver m).left)
          (Stack.StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left) v0) :=
      ((R.points_stageTransitionOver_comp hcompare a _).trans
        ((congrArg _ (StackPoints.mk_eq_quot_mk _)).trans hξi)).trans eR.symm
    have hψ : Stack.StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left) v0 =
        Stack.StackPoints.mk ⟨Spec (V.residueField v0), hsV,
          ((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
            (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
              (.mk (op V))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))⟩ := by
      rw [Stack.StackPoints.ofScheme_eq_ofObj]
      exact (Stack.StackPoints.ofObj_eq_quot_mk _ v0).trans
        (Stack.StackPoints.mk_eq_quot_mk _).symm
    have eL : Classical.choose (Stack.points_map_continuous (R.stageToColimitOver m).left)
          (Classical.choose (Stack.points_map_continuous (R.stageTransitionOver a).left)
            (StackPoints.mk ⟨Ti, hTi,
              (inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2⟩)) =
        Stack.StackPoints.mk ⟨Ti, hTi,
          ((R.stageToColimitOver m).left.app (.mk (op Ti))).toFunctor.obj
            (((R.stageTransitionOver a).left.app (.mk (op Ti))).toFunctor.obj
              ((inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2))⟩ :=
      (congrArg _ (Stack.points_map_apply_mk _ _ hf_a Ti hTi _)).trans
        (Stack.points_map_apply_mk _ _ hf_m Ti hTi _)
    have eRmk : Classical.choose (Stack.points_map_continuous (R.stageToColimitOver m).left)
          (Stack.StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left) v0) =
        Stack.StackPoints.mk ⟨Spec (V.residueField v0), hsV,
          ((R.stageToColimitOver m).left.app (.mk (op (Spec (V.residueField v0))))).toFunctor.obj
            (((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
                (.mk (op V))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)))⟩ := by
      rw [hψ]
      exact Stack.points_map_apply_mk _ _ hf_m _ hsV _
    have hmk : Stack.StackPoints.mk ⟨Ti, hTi,
          ((R.stageToColimitOver m).left.app (.mk (op Ti))).toFunctor.obj
            (((R.stageTransitionOver a).left.app (.mk (op Ti))).toFunctor.obj
              ((inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2))⟩ =
        Stack.StackPoints.mk ⟨Spec (V.residueField v0), hsV,
          ((R.stageToColimitOver m).left.app (.mk (op (Spec (V.residueField v0))))).toFunctor.obj
            (((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
                (.mk (op V))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)))⟩ :=
      eL.symm.trans (hEq.trans eRmk)
    rw [StackPoints.mk_eq_mk, Stack.StackPoints.eqvGen_rel_iff, Stack.StackPoints.rel_iff] at hmk
    obtain ⟨L, hL, α, β, ⟨ε⟩⟩ := hmk
    have pullIso : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {W' W'' : Over S}
        (φ : W'' ⟶ W') (y : F.obj ⟨op W'⟩),
        ((sliceExtension F).map φ.left.op.toLoc).toFunctor.obj
            ((inclFibre (F := F) W'.left W'.hom).obj y) ≅
          (inclFibre (F := F) W''.left W''.hom).obj
            ((F.map φ.op.toLoc).toFunctor.obj y) :=
      fun φ y => eqToIso (pullObj_mk φ y).symm
    have natIso : ∀ {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (γ : F ⟶ H)
        {W' W'' : Over S} (φ : W'' ⟶ W') (y : F.obj ⟨op W'⟩),
        ((H.map φ.op.toLoc).toFunctor.obj ((γ.app ⟨op W'⟩).toFunctor.obj y) ≅
          ((γ.app ⟨op W''⟩).toFunctor.obj ((F.map φ.op.toLoc).toFunctor.obj y))) :=
      by
        intros F H γ W' W'' φ y
        exact ((Cat.Hom.toNatIso (γ.naturality (Quiver.Hom.op φ).toLoc)).app y).symm
    obtain ⟨c1⟩ := R.stageTransitionOver_inclFibre_iso a Ti gTi xi2
    obtain ⟨c2⟩ := R.stageToColimitOver_inclFibre_iso m Ti gTi
      (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk gTi)⟩).toFunctor.obj xi2)
    have cA1 : ((R.stackOver.X.toSchPseudofunctor.map α.op.toLoc).toFunctor.obj
          (((R.stageToColimitOver m).left.app (.mk (op Ti))).toFunctor.obj
            (((R.stageTransitionOver a).left.app (.mk (op Ti))).toFunctor.obj
              ((inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2)))) ≅
        (inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).obj
          (((R.colimit.cocone.leg m).hom.app ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk α rfl).op.toLoc).toFunctor.obj
              (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk gTi)⟩).toFunctor.obj xi2))) :=
      ((R.stackOver.X.toSchPseudofunctor.map α.op.toLoc).toFunctor.mapIso
        (((R.stageToColimitOver m).left.app (.mk (op Ti))).toFunctor.mapIso c1 ≪≫ c2)) ≪≫
        pullIso (Over.homMk α rfl : Over.mk (α ≫ gTi) ⟶ Over.mk gTi) _ ≪≫
        (inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).mapIso
          (natIso (R.colimit.cocone.leg m).hom (Over.homMk α rfl : Over.mk (α ≫ gTi) ⟶ Over.mk gTi) _)
    have cψ : (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
            (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) ≅
        ((R.stageTransitionOver b).left.app (.mk (op V))).toFunctor.obj
          ((q.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) := Iso.refl _
    obtain ⟨c3⟩ := R.stageTransitionOver_inclFibre_iso b V gj xj
    have cB0 : ((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
          (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
            (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) ≅
        (inclFibre (F := (R.stages.diagram.obj ⟨m⟩).val) (Spec (V.residueField v0))
          (V.fromSpecResidueField v0 ≫ gj)).obj
          (((R.stages.diagram.obj ⟨m⟩).val.map
            (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj
            (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)) :=
      ((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.mapIso
        (cψ ≪≫ ((R.stageTransitionOver b).left.app (.mk (op V))).toFunctor.mapIso cq ≪≫ c3) ≪≫
        pullIso (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj) _
    obtain ⟨c4⟩ := R.stageToColimitOver_inclFibre_iso m (Spec (V.residueField v0))
      (V.fromSpecResidueField v0 ≫ gj)
      (((R.stages.diagram.obj ⟨m⟩).val.map
        (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj
        (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj))
    have cB1a : ((R.stackOver.X.toSchPseudofunctor.map β.op.toLoc).toFunctor.obj
          (((R.stageToColimitOver m).left.app
            (.mk (op (Spec (V.residueField v0))))).toFunctor.obj
            (((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
                (.mk (op V))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))))) ≅
        (inclFibre (F := R.colimit.stackification.stack.val) L
          (β ≫ (V.fromSpecResidueField v0 ≫ gj))).obj
          (((R.colimit.stackification.stack.val.map
            (Over.homMk β rfl).op.toLoc).toFunctor.obj
            (((R.colimit.cocone.leg m).hom.app
              ⟨op (Over.mk (V.fromSpecResidueField v0 ≫ gj))⟩).toFunctor.obj
              (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj))))) :=
      ((R.stackOver.X.toSchPseudofunctor.map β.op.toLoc).toFunctor.mapIso
        (((R.stageToColimitOver m).left.app
          (.mk (op (Spec (V.residueField v0))))).toFunctor.mapIso cB0 ≪≫ c4)) ≪≫
        pullIso (Over.homMk β rfl : Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)) ⟶ Over.mk (V.fromSpecResidueField v0 ≫ gj)) _
    have cB1b : ((R.colimit.stackification.stack.val.map
          (Over.homMk β rfl).op.toLoc).toFunctor.obj
          (((R.colimit.cocone.leg m).hom.app
            ⟨op (Over.mk (V.fromSpecResidueField v0 ≫ gj))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)))) ≅
        (((R.colimit.cocone.leg m).hom.app
          ⟨op (Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)))⟩).toFunctor.obj
          (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk β rfl).op.toLoc).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)))) :=
      by
        convert @natIso (R.stages.diagram.obj ⟨m⟩).val R.colimit.stackification.stack.val
          (R.colimit.cocone.leg m).hom (Over.mk (V.fromSpecResidueField v0 ≫ gj))
          (Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)))
          (Over.homMk β rfl : Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)) ⟶ Over.mk (V.fromSpecResidueField v0 ≫ gj))
          (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)) using 2
    have cB1 : ((R.stackOver.X.toSchPseudofunctor.map β.op.toLoc).toFunctor.obj
          (((R.stageToColimitOver m).left.app
            (.mk (op (Spec (V.residueField v0))))).toFunctor.obj
            (((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
                (.mk (op V))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))))) ≅
        (inclFibre (F := R.colimit.stackification.stack.val) L
          (β ≫ (V.fromSpecResidueField v0 ≫ gj))).obj
          (((R.colimit.cocone.leg m).hom.app
            ⟨op (Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk β rfl).op.toLoc).toFunctor.obj
              (((R.stages.diagram.obj ⟨m⟩).val.map
                (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj
                (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)))) :=
      cB1a ≪≫ (inclFibre (F := R.colimit.stackification.stack.val) L
        (β ≫ (V.fromSpecResidueField v0 ≫ gj))).mapIso cB1b
    have hE : (inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).obj
          (((R.colimit.cocone.leg m).hom.app ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk α rfl).op.toLoc).toFunctor.obj
              (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk gTi)⟩).toFunctor.obj xi2))) ≅
        (inclFibre (F := R.colimit.stackification.stack.val) L
          (β ≫ (V.fromSpecResidueField v0 ≫ gj))).obj
          (((R.colimit.cocone.leg m).hom.app
            ⟨op (Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk β rfl).op.toLoc).toFunctor.obj
              (((R.stages.diagram.obj ⟨m⟩).val.map
                (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj
                (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)))) :=
      cA1.symm ≪≫ ε ≪≫ cB1
    have hγL : α ≫ gTi = (β ≫ V.fromSpecResidueField v0) ≫ gj :=
      eq_of_inclFibre_iso hE
    set e : Over.mk (α ≫ gTi) ⟶ Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)) :=
      eqToHom (congrArg Over.mk hγL) with hedef
    have hpull : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (z : (sliceExtension F).obj ⟨op L⟩),
        ((sliceExtension F).map e.left.op.toLoc).toFunctor.obj z ≅ z := by
      have key : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {a b : L ⟶ S} (h : a = b)
          (z : (sliceExtension F).obj ⟨op L⟩),
          ((sliceExtension F).map
            (eqToHom (congrArg Over.left (congrArg Over.mk h))).op.toLoc).toFunctor.obj z ≅ z := by
        intro F a b h
        induction h with
        | refl =>
          intro z
          exact (Cat.Hom.toNatIso ((sliceExtension F).mapId _)).app z
      intro F z
      rw [hedef, Over.eqToHom_left]
      exact key hγL z
    have hFL2 : (inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).obj
          (((R.colimit.cocone.leg m).hom.app ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk α rfl).op.toLoc).toFunctor.obj
              (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk gTi)⟩).toFunctor.obj xi2))) ≅
        (inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).obj
          (((R.colimit.cocone.leg m).hom.app ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map e.op.toLoc).toFunctor.obj
              (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk β rfl).op.toLoc).toFunctor.obj
                (((R.stages.diagram.obj ⟨m⟩).val.map
                  (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj
                  (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj))))) :=
      hE ≪≫ (hpull _).symm ≪≫ (eqToIso (pullObj_mk e _)).symm ≪≫
        (inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).mapIso
          (natIso (R.colimit.cocone.leg m).hom e _)
    haveI hfull : ((R.colimit.cocone.leg m).hom.app
        ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.Full := (hff m (Over.mk (α ≫ gTi))).1
    haveI hfaith : ((R.colimit.cocone.leg m).hom.app
        ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.Faithful := (hff m (Over.mk (α ≫ gTi))).2
    have σ : (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk α rfl).op.toLoc).toFunctor.obj
          (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk gTi)⟩).toFunctor.obj xi2)) ≅
        (((R.stages.diagram.obj ⟨m⟩).val.map e.op.toLoc).toFunctor.obj
          (((R.stages.diagram.obj ⟨m⟩).val.map (Over.homMk β rfl).op.toLoc).toFunctor.obj
            (((R.stages.diagram.obj ⟨m⟩).val.map
              (Over.homMk (V.fromSpecResidueField v0) rfl : Over.mk (V.fromSpecResidueField v0 ≫ gj) ⟶ Over.mk gj).op.toLoc).toFunctor.obj
              (((R.stages.diagram.map ⟨b⟩).hom.app ⟨op (Over.mk gj)⟩).toFunctor.obj xj)))) :=
      ((R.colimit.cocone.leg m).hom.app ⟨op (Over.mk (α ≫ gTi))⟩).toFunctor.preimageIso
        ((inclFibre (F := R.colimit.stackification.stack.val) L (α ≫ gTi)).preimageIso hFL2)
    have relIso : ((R.stages.stageOver m).X.toSchPseudofunctor.map α.op.toLoc).toFunctor.obj
          (((R.stageTransitionOver a).left.app (.mk (op Ti))).toFunctor.obj
            ((inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2)) ≅
        ((R.stages.stageOver m).X.toSchPseudofunctor.map β.op.toLoc).toFunctor.obj
          (((R.stages.stageOver m).X.toSchPseudofunctor.map (V.fromSpecResidueField v0).op.toLoc).toFunctor.obj
            (((Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left).app
              (.mk (op V))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))) :=
      (((R.stages.stageOver m).X.toSchPseudofunctor.map α.op.toLoc).toFunctor.mapIso c1 ≪≫
        pullIso (Over.homMk α rfl : Over.mk (α ≫ gTi) ⟶ Over.mk gTi) _) ≪≫
        (inclFibre (F := (R.stages.diagram.obj ⟨m⟩).val) L (α ≫ gTi)).mapIso σ ≪≫
        (eqToIso (pullObj_mk e _) ≪≫ hpull _) ≪≫
        (eqToIso (pullObj_mk (Over.homMk β rfl : Over.mk (β ≫ (V.fromSpecResidueField v0 ≫ gj)) ⟶ Over.mk (V.fromSpecResidueField v0 ≫ gj)) _)) ≪≫
        ((R.stages.stageOver m).X.toSchPseudofunctor.map β.op.toLoc).toFunctor.mapIso cB0.symm
    refine ⟨StackPoints.mk ⟨Ti, hTi,
      (inclFibre (F := (R.stages.diagram.obj ⟨i⟩).val) Ti gTi).obj xi2⟩, ?_⟩
    refine (Stack.points_map_apply_mk _ _ hf_a Ti hTi _).trans ?_
    rw [hψ]
    exact StackPoints.mk_eq_mk.2 (Stack.StackPoints.eqvGen_rel_iff.2
      (Stack.StackPoints.rel_iff.2 ⟨L, hL, α, β, ⟨relIso⟩⟩))
  have hNopen : IsOpen ((Stack.StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left)) ⁻¹'
      Set.range (Classical.choose
        (Stack.points_map_continuous (R.stageTransitionOver a).left))) :=
    (Stack.StackPoints.isOpen_iff_ofScheme.mp
      (R.stageTransitionOver_points_range_isOpen hDM hQS hLfp a)) V
      (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left)
  refine ⟨(g '' ((Stack.StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp q (R.stageTransitionOver b).left)) ⁻¹'
      Set.range (Classical.choose
        (Stack.points_map_continuous (R.stageTransitionOver a).left)))),
    ?_, ?_, ⟨v0, hvN, hv0⟩⟩
  · rintro y ⟨v, hvN', rfl⟩
    obtain ⟨ξv, hξv⟩ := hvN'
    refine ⟨ξv, ?_⟩
    exact ((R.points_stageTransitionOver_comp hcompare a ξv).symm.trans
      ((congrArg _ hξv).trans ((congrArg _ (hmap (R.stageTransitionOver b).left V q v).symm).trans
        ((R.points_stageTransitionOver_comp hcompare b _).trans
          ((hmap (R.stageToColimitOver j).left V q v).trans
            ((hq v).trans (Stack.ofScheme_schemeStackMap_comp g p v)))))))
  · haveI : Flat g := hflat
    haveI : LocallyOfFinitePresentation g := hlfp
    exact (Scheme.Hom.isOpenMap g) _ hNopen
