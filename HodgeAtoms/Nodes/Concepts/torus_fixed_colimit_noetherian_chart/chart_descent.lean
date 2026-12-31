module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.source_embedding
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.stage_descent
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- Compatibility of the extended colimit evaluation with the stage evaluations. -/
theorem ReparametrizedHomotopyFixedData.stageEvaluationIso
    (R : ReparametrizedHomotopyFixedData X A) (i : TorusReparametrizations T) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (R.stages.stageOver i).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor))
      ((R.stageToColimitOver i).left.vcomp R.toOriginalOver.left)
      (R.stages.stageToOriginalOver i).left) := by
  let Y := R.stages.diagram.obj ⟨i⟩
  let L := R.colimit.stackification.stack
  let l := (R.colimit.cocone.leg i).hom
  let q := R.toOriginal.hom
  obtain ⟨e⟩ := R.toOriginalOver_iso
  have c := StackOver.ofSliceMapComp Y.property.1 L.property.1 X.property.1
    Y.property.2 L.property.2 X.property.2 l q (l ≫ q)
    (Pseudofunctor.CoGrothendieck.mapCompIso l q).symm (by
      intro x
      rfl)
  have d : l ≫ q ≅ (R.stages.forget.leg i).hom :=
    (stackUnderlying (Scheme.fppfTopology.over S)).toPrelaxFunctor.map₂Iso
      (R.compatible.choose i)
  obtain ⟨d'⟩ := StackOver.ofSliceMap_iso_of_iso
    Y.property.1 X.property.1 Y.property.2 X.property.2 d
  rw [R.stageToColimitOver_def, R.stages.stageToOriginalOver_eq]
  exact ⟨Bicategory.whiskerLeftIso
    (show (R.stages.stageOver i).X.toSchPseudofunctor ⟶ R.stackOver.X.toSchPseudofunctor from
      (StackOver.ofSliceMap Y.property.1 L.property.1 Y.property.2 L.property.2 l).left)
    e.symm ≪≫ c ≪≫ d'⟩

/-- It suffices that refinement out of one closed stage be essentially surjective
on objects whose evaluation lies over the given chart. -/
theorem torusFixedColimit_chart_of_lifts (hT : IsSplitTorusOver T)
    (R : ReparametrizedHomotopyFixedData X A) (i : TorusReparametrizations T)
    (hi : Stack.IsClosedImmersion (R.stages.stageToOriginalOver i).left)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U)
      (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLift : ∀ (W : Over S) (m : TorusReparametrizations T) (a : i ⟶ m)
      (z : (R.stages.diagram.obj ⟨m⟩).val.obj ⟨op W⟩) (w : W.left ⟶ U),
      Nonempty (((R.stages.stageToOriginalOver m).left.app ⟨op W.left⟩).toFunctor.obj
        ((inclFibre (F := (R.stages.diagram.obj ⟨m⟩).val) W.left W.hom).obj z) ≅
          (t.app ⟨op W.left⟩).toFunctor.obj ⟨⟨w⟩⟩) →
      ((R.stages.diagram.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor.essImage z) :
    ∃ P : SpaceRep R.toOriginalOver.left t,
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion P.toBase := by
  let L := R.colimit.stackification.stack
  let Y := R.stages.diagram.obj ⟨i⟩
  obtain ⟨hff, hdesc⟩ := torusFixedStage_descent hT R i
  have hFF (b : Scheme.{u}ᵒᵖ) :
      ((R.stageToColimitOver i).left.app ⟨b⟩).toFunctor.Full ∧
      ((R.stageToColimitOver i).left.app ⟨b⟩).toFunctor.Faithful := by
    rw [R.stageToColimitOver_def]
    obtain ⟨c, -⟩ := StackOver.ofSliceMap_comparison Y.property.1 L.property.1
      Y.property.2 L.property.2 (R.colimit.cocone.leg i).hom
    exact ⟨ofSlice_map_full _ _ _ _ _ (fun V => (hff V.unop).1) _ c b,
      ofSlice_map_faithful _ _ _ _ _ (fun V => (hff V.unop).2) _ c b⟩
  obtain ⟨P, hP⟩ := hi.2.2 U t
  obtain ⟨e⟩ := R.stageEvaluationIso i
  suffices h : ∀ b : Scheme.{u}ᵒᵖ, ∀ d : CategoricalPullback
      (R.toOriginalOver.left.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
      ((R.stageToColimitOver i).left.app ⟨b⟩).toFunctor.essImage d.fst by
    obtain ⟨Q, j, hj⟩ := SpaceRep.exists_of_sourceEmbedding
      (R.stageToColimitOver i).left hFF e.hom.as h P
    refine ⟨Q, ?_⟩
    rw [hj]
    let C : MorphismProperty Scheme.{u} := @AlgebraicGeometry.IsClosedImmersion
    exact @MorphismProperty.RespectsIso.precomp _ _ (C.relative yoneda)
      (MorphismProperty.relative_respectsIso C) _ _ _ j.hom _ P.toBase hP
  rintro ⟨V⟩ d
  let y : (totalProj L.val).Fiber V := d.fst
  obtain ⟨p, y₀, hy⟩ : ∃ (p : V ⟶ S) (y₀ : L.val.obj ⟨op (Over.mk p)⟩),
      (inclFibre (F := L.val) V p).obj y₀ = y := ⟨_, _, SliceExtension.mk_eta y⟩
  suffices h : ((R.colimit.cocone.leg i).hom.app ⟨op (Over.mk p)⟩).toFunctor.essImage y₀ by
    obtain ⟨x, ⟨hx⟩⟩ := h
    obtain ⟨c⟩ := R.stageToColimitOver_inclFibre_iso i V p x
    exact ⟨(inclFibre (F := Y.val) V p).obj x,
      ⟨c ≪≫ (inclFibre (F := L.val) V p).mapIso hx ≪≫ eqToIso hy⟩⟩
  apply hdesc
  rintro W g m a z ⟨hz⟩
  apply hLift W m a z (g.left ≫ d.snd.down.as)
  obtain ⟨c⟩ := R.stageToColimitOver_inclFibre_iso m W.left W.hom z
  obtain ⟨em⟩ := R.stageEvaluationIso m
  let x := (inclFibre (F := (R.stages.diagram.obj ⟨m⟩).val) W.left W.hom).obj z
  let θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
    (⟨op W.left⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).toPrelaxFunctor.map₂Iso em
  let r := R.toOriginalOver.left
  let M := R.stackOver.X.toSchPseudofunctor
  let B := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor
  have hres : (inclFibre (F := L.val) W.left W.hom).obj
      ((L.val.map g.op.toLoc).toFunctor.obj y₀) = (M.map g.left.op.toLoc).toFunctor.obj d.fst :=
    (pullObj_mk (F := L.val) g y₀).trans (congrArg (SliceExtension.pull g.left).obj hy)
  exact ⟨((Cat.Hom.toNatIso θ).app x).symm ≪≫
    (r.app ⟨op W.left⟩).toFunctor.mapIso
      (c ≪≫ (inclFibre (F := L.val) W.left W.hom).mapIso hz ≪≫ eqToIso hres) ≪≫
    (Cat.Hom.toNatIso (r.naturality g.left.op.toLoc)).app d.fst ≪≫
    (B.map g.left.op.toLoc).toFunctor.mapIso d.iso ≪≫
    ((Cat.Hom.toNatIso (t.naturality g.left.op.toLoc)).app d.snd).symm⟩

end HodgeAtoms
