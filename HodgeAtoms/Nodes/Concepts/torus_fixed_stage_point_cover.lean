module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.open_refinement
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.open_stage
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.faithful
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit.legs_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.stackification.fppf_local
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The stage images form a directed open cover of the colimit. -/
@[blueprint "torus_fixed_stage_point_cover"]
theorem torusFixedStage_pointCover
    {S : Scheme.{u}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩)))) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X A,
    let f : (i : TorusReparametrizations T) →
        Stack.StackPoints (R.stages.stageOver i).X → Stack.StackPoints R.stackOver.X :=
      fun i => Classical.choose (Stack.points_map_continuous (R.stageToColimitOver i).left)
    (∀ i, IsOpen (Set.range (f i))) ∧
      Directed (· ⊆ ·) (fun i => Set.range (f i)) ∧
      (⋃ i, Set.range (f i)) = Set.univ := by
  intro R f
  have hinst : IsFiltered (TorusReparametrizations T) :=
    (torusReparametrizations_isFiltered hT).1
  obtain ⟨powers, _, hcof, _⟩ := (torusReparametrizations_isFiltered hT).2
  have htfull (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S) :
      ((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.Full :=
    torusFixedRefinement_sliceFull X A R.stages a (op V)
  have htfaith (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S) :
      ((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.Faithful :=
    torusFixedRefinement_faithful R.stages V a
  have hpw (V : Over S) := R.colimit.leg_app_fullyFaithful powers hcof V
    (fun k m a => htfull k m a V) (fun k m a => htfaith k m a V)
  have hl : ∀ k, (R.colimit.cocone.leg k).hom =
      R.colimit.pointwiseCocone.leg k ≫ R.colimit.stackification.η :=
    fun k => R.colimit.isBicolimit.1 k
  have hff : ∀ (m : TorusReparametrizations T) (V : Over S),
      ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.Full ∧
        ((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.Faithful := by
    intro m V
    have : ((R.stages.diagram.comp
        (stackUnderlying (Scheme.fppfTopology.over S))).obj ⟨m⟩).IsStack
        (Scheme.fppfTopology.over S) := (R.stages.diagram.obj ⟨m⟩).property.2
    rw [hl m]
    exact Stackification.fppf_comp_fullyFaithful (R.colimit.pointwiseCocone.leg m)
      (fun a => ((hpw a.as.unop).1 m).1) (fun a => ((hpw a.as.unop).1 m).2)
      R.colimit.stackification V
  have hcompare : ∀ (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S)
      (x : (R.stages.diagram.obj ⟨k⟩).val.obj ⟨op V⟩),
      Nonempty (((R.colimit.cocone.leg m).hom.app ⟨op V⟩).toFunctor.obj
          (((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x) ≅
        ((R.colimit.cocone.leg k).hom.app ⟨op V⟩).toFunctor.obj x) := by
    intro k m a V x
    have θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
      (⟨op V⟩ : LocallyDiscrete (Over S)ᵒᵖ)).toPrelaxFunctor.map₂Iso
      ((stackUnderlying (Scheme.fppfTopology.over S)).toPrelaxFunctor.map₂Iso
        (R.colimit.cocone.compare a))
    exact ⟨(Cat.Hom.toNatIso θ).app x⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact R.stageToColimitOver_points_range_isOpen hDM hQS hLfp
      (fun W q => (hpw W).2 q) hl hcompare hff i
  · intro i j
    refine ⟨IsFiltered.max i j, ?_, ?_⟩
    · intro y hy
      obtain ⟨ξ, rfl⟩ := hy
      exact ⟨Classical.choose
          (Stack.points_map_continuous (R.stageTransitionOver (IsFiltered.leftToMax i j)).left) ξ,
        R.points_stageTransitionOver_comp hcompare (IsFiltered.leftToMax i j) ξ⟩
    · intro y hy
      obtain ⟨ξ, rfl⟩ := hy
      exact ⟨Classical.choose
          (Stack.points_map_continuous (R.stageTransitionOver (IsFiltered.rightToMax i j)).left) ξ,
        R.points_stageTransitionOver_comp hcompare (IsFiltered.rightToMax i j) ξ⟩
  · apply Set.eq_univ_of_forall
    intro pt
    obtain ⟨j, ξ, hξ⟩ := R.exists_points_eq (fun W q => (hpw W).2 q) hl pt
    exact Set.mem_iUnion.2 ⟨j, ξ, hξ⟩

end HodgeAtoms
