module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.common_isogeny.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_compact.of_closed
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.GroupScheme
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

namespace HodgeAtoms

/-- A common self-isogeny stabilizes a finite family of reparametrized fixed stacks whose
evaluations are closed immersions, and the same holds for all further self-isogenies factoring through it. -/
theorem torusFixed_finite_stabilization_of_closed
    {S : Scheme.{u}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    [IsLocallyNoetherian S] {ι : Type v} [Fintype ι]
    (X : ι → FppfSliceStack S)
    (A : ∀ i, CoherentGroupPresheafAction (yonedaGrp.obj T) (X i).val)
    (hDM : ∀ i, IsDeligneMumford (Stack.StackOver.ofSlice (X i).val (X i).property.1 (X i).property.2).X)
    (hQC : ∀ i, IsCompact (Set.univ :
      Set (Stack.StackPoints (Stack.StackOver.ofSlice (X i).val (X i).property.1 (X i).property.2).X)))
    (hQS : ∀ i, Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice (X i).val (X i).property.1 (X i).property.2).X)
    (hLfp : ∀ i,
      let X₀ := Stack.StackOver.ofSlice (X i).val (X i).property.1 (X i).property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩)))) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ∀ i, ReparametrizedHomotopyFixedData (X i) (A i),
    (∀ i, Stack.IsClosedImmersion (R i).toOriginalOver.left) →
    ∃ b : {b : T ⟶ T // IsIsogeny b}, ∀ σ : {σ : T ⟶ T // IsIsogeny σ},
      (∃ t : {t : T ⟶ T // IsIsogeny t}, t.val ≫ b.val = σ.val) →
      ∀ i, ∀ U : (Over S)ᵒᵖ,
        (((stackUnderlying (Scheme.fppfTopology.over S)).map ((R i).colimit.cocone.leg
          (TorusReparametrizations.ofIsogeny σ.val hT σ.property))).app ⟨U⟩).toFunctor.IsEquivalence := by
  let _ := (torusReparametrizations_isFiltered hT).1
  let _ : Nonempty (TorusReparametrizations T) := IsFiltered.nonempty
  refine fun R hclosed => ?_
  have cover (i : ι) : ∃ k : TorusReparametrizations T,
      Function.Surjective (Classical.choose (Stack.points_map_continuous
        ((R i).stageToColimitOver k).left)) := by
    have hc := torusFixedColimit_compact_of_closed hT (X i) (A i) (hQC i) (R i) (hclosed i)
    obtain ⟨ho, hd, hu⟩ := torusFixedStage_pointCover hT (X i) (A i) (hDM i) (hQS i) (hLfp i) (R i)
    obtain ⟨k, hk⟩ := hc.elim_directed_cover _ ho (subset_of_eq hu.symm) hd
    exact ⟨k, fun x => hk (Set.mem_univ x)⟩
  obtain ⟨stage, hs⟩ := Classical.skolem.mp cover
  obtain ⟨b, hb⟩ := TorusReparametrizations.exists_common_self_refinement hT stage
  refine ⟨b, fun σ hσ i => ?_⟩
  let m := TorusReparametrizations.ofIsogeny σ.val hT σ.property
  obtain ⟨a⟩ := hb σ hσ i
  refine torusFixedStage_equivalence_of_surjective hT (X i) (A i) (hDM i) (hQS i) (hLfp i) m (R i) ?_
  intro x
  obtain ⟨ξ, rfl⟩ := hs i x
  refine ⟨_, (R i).points_stageTransitionOver_comp ?_ a ξ⟩
  intro k l f V y
  have θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
    (⟨op V⟩ : LocallyDiscrete (Over S)ᵒᵖ)).toPrelaxFunctor.map₂Iso
    ((stackUnderlying (Scheme.fppfTopology.over S)).toPrelaxFunctor.map₂Iso
      ((R i).colimit.cocone.compare f))
  exact ⟨(Cat.Hom.toNatIso θ).app y⟩

end HodgeAtoms
