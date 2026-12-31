module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.fixed_stack_closed
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_sections_local
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.stable_lines
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Evaluation from the reparametrized torus fixed stack of the stable map stack of a smooth
projective complex variety with split torus action is a closed immersion. -/
theorem stableMapFixedStack_closedImmersion
    (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      Stack.IsClosedImmersion R.toOriginalOver.left := by
  intro T hT X
  have hf := (torusReparametrizations_isFiltered hT).1
  let M := X.toStackOver
  have hloc : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack M := by
    obtain ⟨h, A, _, ha⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp X.isDM.2.2
    exact (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff M).mpr ⟨h, A, ha⟩
  refine torusFixed_closedImmersion_of_loopMatrices hT X.stack X.action X.isDM.1
    (isSeparatedDMFiniteType_hasQcqsDiagonal X.isDM) hloc X.isDM.2.1 ?_ ?_
  · intro X₀ U a b hab P
    refine ((isProperHom_iff P.isomToBase).mp ?_).1
    refine ((dmFiniteTypeProperStacks_isSeparated_iff M).mp X.isDM.2.1).2 U a b ?_ P
    exact congrArg (fun f : StackInGroupoids.Hom (schemeStack U) (schemeStack (Spec (.of ℂ))) =>
      Stack.pt (yoneda.obj (Spec (.of ℂ))) ((f.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)) hab
  · intro A₀ _ b x y
    rcases degreeStableMap_empty_or_loopLines Y T hT (splitTorusOverSpecIso ℂ _).symm n β with
      h | h
    · exact ((h (Over.mk b) ⟨y⟩).false x).elim
    · have hcl := degreeStableMapProperty_isClosed Y n β
      let X₀ : FppfSliceStack (Spec (CommRingCat.of ℂ)) :=
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
      have hL : Nonempty (LoopLines (X := X₀)
          ((degreeStableMapCoherentAction Y T hT n β).restrictGroup (yonedaGrp.map (𝟙 T)))) := by
        rw [CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T
          (degreeStableMapCoherentAction Y T hT n β)]
        exact h
      exact hL.some.toLoopSections.exists_hasLoopMatrices A₀ b x y

end HodgeAtoms
