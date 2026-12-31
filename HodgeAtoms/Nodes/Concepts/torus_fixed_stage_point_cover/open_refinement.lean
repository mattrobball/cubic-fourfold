module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.of_slice_map_full
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion

/-! # Openness of the points range of a refinement transition -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A map representable by algebraic spaces with open immersion projections is a
representable open immersion of stacks: the representing space over a scheme chart is
in fact represented by the pullback scheme along the identity. -/
theorem representableOpenImmersion_of_presheaf_isOpenImmersion {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G}
    (hf : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => IsOpenImmersion g) q) f) :
    representableOpenImmersion G F f := by
  refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hf.2.2 T t
  have pb := hR.1.isPullback (𝟙 (yoneda.obj T))
  have hkIso : IsIso (hR.1.fst (𝟙 (yoneda.obj T))) := pb.isIso_fst_of_isIso
  have hj : IsOpenImmersion (hR.1.snd (𝟙 (yoneda.obj T))) := hR.2 _ _ _ pb
  refine ⟨R, hR.1.pullback (𝟙 (yoneda.obj T)),
    (asIso (hR.1.fst (𝟙 (yoneda.obj T)))).symm, ?_⟩
  have hk : hR.1.fst (𝟙 (yoneda.obj T)) ≫ R.toBase =
      yoneda.map (hR.1.snd (𝟙 (yoneda.obj T))) := by
    refine pb.w.trans ?_
    exact Category.comp_id _
  rw [show ((asIso (hR.1.fst (𝟙 (yoneda.obj T)))).symm).inv =
      hR.1.fst (𝟙 (yoneda.obj T)) from rfl, hk, Functor.preimage_map]
  exact hj

end HodgeAtoms.Stack

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- The points map of an extended refinement transition has open range. -/
theorem ReparametrizedHomotopyFixedData.stageTransitionOver_points_range_isOpen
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
    {k m : TorusReparametrizations T} (a : k ⟶ m) :
    @IsOpen _ (Stack.StackPoints.instTopologicalSpace (R.stages.stageOver m).X)
      (Set.range
        (Classical.choose (Stack.points_map_continuous (R.stageTransitionOver a).left))) := by
  rw [R.stageTransitionOver_def a]
  obtain ⟨e, he⟩ := Classical.choose_spec (Stack.StackOver.ofSlice_map_exists
    (R.stages.diagram.obj ⟨k⟩).property.1 (R.stages.diagram.obj ⟨m⟩).property.1
    (R.stages.diagram.obj ⟨k⟩).property.2 (R.stages.diagram.obj ⟨m⟩).property.2
    ((R.stages.diagram.map ⟨a⟩).hom))
  have hfp := torusFixedRefinement_flatFp X A hDM hQS hLfp R.stages a
  have hopen := Stack.isRepresentableWith_openImmersion_of_full
    (fun b => Stack.StackOver.ofSlice_map_full _ _ _ _ _
      (torusFixedRefinement_sliceFull X A R.stages a) _ e he b) hfp
  have hf := (Classical.choose_spec
    (Stack.points_map_continuous (R.stageTransitionOver a).left)).2
  rw [R.stageTransitionOver_def a] at hf
  exact Stack.dmFiniteTypeProperStacks_pointsTopology _ ▸
    Stack.IntegralSubstack.representableOpenImmersion_points_range_isOpen _
      (Stack.representableOpenImmersion_of_presheaf_isOpenImmersion hopen) _ hf

end HodgeAtoms
