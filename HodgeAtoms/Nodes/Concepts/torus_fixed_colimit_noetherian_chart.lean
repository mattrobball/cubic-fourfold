module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.chart_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.stage_lift
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.torsion
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.kernel_roots.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The colimit evaluation pulls back to a closed subscheme on a Noetherian affine test. -/
@[blueprint "torus_fixed_colimit_noetherian_chart"]
theorem torusFixedColimit_noetherianChart
    {S : Scheme.{u}} [IsLocallyNoetherian S] {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLft : Stack.dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X A,
    (∀ i, Stack.IsClosedImmersion (R.stages.stageToOriginalOver i).left) →
    ∀ (U : Scheme.{u}) [IsAffine U] [IsLocallyNoetherian U]
      (t : StackInGroupoids.Hom (Stack.schemeStack U)
        (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X),
      ∃ P : Stack.SpaceRep R.toOriginalOver.left t,
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion P.toBase := by
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R hStage U _ _ t
  obtain ⟨N, hN, hb⟩ := Stack.dmChart_torsion_bound hDM hQS t
  obtain ⟨i, hi⟩ := TorusReparametrizations.exists_stage_kernel_roots hT N hN
  refine torusFixedColimit_chart_of_lifts hT R i (hStage i) t ?_
  intro W j a z w hz
  refine R.stages.lift_of_kernel_roots hDM hSep a N (hi j a) W z ?_
  refine R.stages.restricted_end_bound t N ?_ j W z w hz
  intro V p
  have h := hb V p
  rw [Stack.StacksBridge.mapObj_eq] at h
  exact h

end HodgeAtoms
