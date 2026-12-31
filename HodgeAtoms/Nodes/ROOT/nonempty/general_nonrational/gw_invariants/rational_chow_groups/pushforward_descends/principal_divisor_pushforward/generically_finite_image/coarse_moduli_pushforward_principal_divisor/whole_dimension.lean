module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_initiality_of_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The whole closed substack of a coarse moduli space `M` of the source `S = W~` of a
normalization datum `ν : W~ ⟶ W` of an integral closed substack `W` of dimension `k + 1`:
an integral closed substack of `M` (as a stack over the field) whose underlying closed
substack is the whole of `M` and whose dimension is `k + 1`. Integrality of `M` is
`integral_coarse_moduli_space`; the dimension is transported from `W` through
`source_dimension_eq` and the coarse point-space homeomorphism. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package.whole_dimension"]
theorem coarsePackage_wholeDimension {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (_ : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left) :
    ∃ (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M)),
      MWhole.W.objects.prop = ⊤ ∧
      MWhole.dimension =
        if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥ := by
  rename_i hCoarse
  classical
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hInt : integralAlgebraicSpace M.left := by
    haveI : ν.sourceWhole.W.objects.IsClosedUnderMapObj :=
      ν.sourceWhole.W.isClosedUnderMapObj
    let e : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
    let e' : StackInGroupoids.Hom ν.source.X ν.sourceWhole.W.toStack :=
      ν.sourceWhole.W.lift (𝟙 ν.source.X.toSchPseudofunctor)
        (fun _ _ => by rw [ν.source_is_whole]; trivial)
    have he : ∀ b : Scheme.{u}ᵒᵖ, ((e.app ⟨b⟩).toFunctor).IsEquivalence := by
      intro b
      have hff := (ν.sourceWhole.W.objects.prop ⟨b⟩).fullyFaithfulι
      exact { faithful := hff.faithful
              full := hff.full
              essSurj := ⟨fun y => ⟨⟨y, by rw [ν.source_is_whole]; trivial⟩,
                ⟨Iso.refl y⟩⟩⟩ }
    have hProps := closedSubstack_inherits_stack_properties ν.source ν.sourceWhole
    have hCoarseW : coarseModuliSpaceDMStack (ν.sourceWhole.W.toStackOver ν.source)
        hProps.1 hProps.2.1 hProps.2.2 M.left (e.vcomp π.left) := by
      refine ⟨coarseInitiality_of_equiv e he π.left hCoarse.1, ?_⟩
      refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_)
        (fun L _ _ x₁ x₂ hEq => ?_)
      · obtain ⟨y, hy⟩ := hCoarse.2.exists_obj L m
        exact ⟨(e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj y, hy⟩
      · obtain ⟨i⟩ := hCoarse.2.nonempty_iso_obj L hEq
        exact ⟨(Iso.refl _) ≪≫
          (e'.app ⟨op (Spec (.of L))⟩).toFunctor.mapIso i ≪≫ (Iso.refl _)⟩
    exact integral_coarse_moduli_space ν.source ν.sourceWhole M.left
      ⟨hProps.1, hProps.2.1, hProps.2.2, e.vcomp π.left, hCoarseW⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M).X
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    ν.sourceWhole.irreducible
  have hSrcIrr : IrreducibleSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    Function.Surjective.irreducibleSpace ν.sourceWhole.W.pointsMap_embedding.continuous
      (ν.sourceWhole.W.pointsMap_surjective_of_objects_top ν.source_is_whole)
  obtain ⟨eS, -⟩ := coarseMap_pointsHomeomorph hS M π hCoarse
  have hMIrrPts : IrreducibleSpace (Points M.left.obj) :=
    eS.irreducibleSpace_iff.mp hSrcIrr
  obtain ⟨eA, -⟩ := points_space_agreement_homeomorph M.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)
  have hMIrrStack : @IrreducibleSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left))
      (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)) :=
    eA.irreducibleSpace_iff.mp hMIrrPts
  have hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology
      (StackOver.ofAlgSpace M).X) Set.univ :=
    hMIrrStack.isIrreducible_univ
  obtain ⟨MWhole, hMWhole⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible
      (StackOver.ofAlgSpace M) hM Set.univ isClosed_univ hTirr
  have hTop : MWhole.W.objects.prop = ⊤ := by
    obtain ⟨U, a, ha⟩ := M.left.property.exists_etaleAtlas
    let πpres : EtalePresentation M.left.obj := ⟨U, a, ha⟩
    have hred : IsReduced U := hInt.2.1 πpres
    let p : StackInGroupoids.Hom (schemeStack U) (StackOver.ofAlgSpace M).X :=
      HodgeAtoms.Stack.ofPresheafHom a
    have hpRep := etalePresentation_representable πpres
    have hpE : IsRepresentableWith (HoldsViaSome @Etale) p := hpRep.1
    have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p := hpRep.2
    have hmemU : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (t : (schemeStack U).toSchPseudofunctor.obj T),
        MWhole.W.objects.prop T ((p.app T).toFunctor.obj t) := by
      intro T t
      haveI : IsReduced U := hred
      refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints p MWhole.W ?_ T t
      intro S hS g
      let afp : StackFieldPoint (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
        ⟨S, hS, (p.app ⟨op S⟩).toFunctor.obj g⟩
      have hmem := (hMWhole afp).mpr (Set.mem_univ _)
      exact hmem
    apply eq_top_iff.mpr
    intro T w _
    have hmem := ClosedSubstack.map_mem_of_etaleAtlas p hpE hpS
      (Pseudofunctor.StrongTrans.id _) MWhole.W hmemU T w
    exact hmem
  refine ⟨MWhole, hTop, ?_⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points MWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology MWhole.W.toStack
  have hdim1 : topologicalKrullDim (dmFiniteTypeProperStacks.points MWhole.W.toStack) =
      MWhole.dimension :=
    integralClosedSubstack_points_dimension (StackOver.ofAlgSpace M) MWhole
  have hdim2 : topologicalKrullDim (dmFiniteTypeProperStacks.points MWhole.W.toStack) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X) :=
    IsHomeomorph.topologicalKrullDim_eq _
      (MWhole.W.pointsMap_embedding.toHomeomorphOfSurjective
        (MWhole.W.pointsMap_surjective_of_objects_top hTop)).isHomeomorph
  obtain ⟨eC, -⟩ := coarseMap_pointsHomeomorph_overBase ν.source hS.1 hS.2.1 hS.2.2
    M.left π.left hCoarse
  have hdim3 : topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points ν.source.X) :=
    (IsHomeomorph.topologicalKrullDim_eq _ eC.isHomeomorph).symm
  have hdim4 : topologicalKrullDim (dmFiniteTypeProperStacks.points ν.source.X) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    (IsHomeomorph.topologicalKrullDim_eq _
      (ν.sourceWhole.W.pointsMap_embedding.toHomeomorphOfSurjective
        (ν.sourceWhole.W.pointsMap_surjective_of_objects_top
          ν.source_is_whole)).isHomeomorph).symm
  have hdim5 : topologicalKrullDim (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) =
      ν.sourceWhole.dimension :=
    integralClosedSubstack_points_dimension ν.source ν.sourceWhole
  rw [← hdim1, hdim2]
  show topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) = _
  rw [hdim3, hdim4, hdim5, source_dimension_eq X W ν, hW]

end HodgeAtoms.Stack
