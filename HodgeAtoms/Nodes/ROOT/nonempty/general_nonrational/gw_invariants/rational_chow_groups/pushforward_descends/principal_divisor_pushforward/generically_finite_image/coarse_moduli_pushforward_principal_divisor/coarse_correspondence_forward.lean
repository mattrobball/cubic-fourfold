module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_inverse_image_component_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_coarse_degree_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Forward correspondence from the equivalence: when the normalization of the whole
coarse space is an equivalence with proper inverse `ē`, every `k`-dimensional integral
closed substack `V` of `M` is the reduced image of a `k`-dimensional integral closed
substack of `M~` under `νM` followed by inclusion. Step of
`generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence.forward"]
theorem coarseDivisor_correspondence_forward {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (ē : StackOver.Hom (StackOver.ofAlgSpace M) νM.source)
    (hēEquiv : ē.left.IsFiberwiseEquiv)
    (hpMEquiv : (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
        νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.IsFiberwiseEquiv)
    (hcomp : Nonempty (((show (StackOver.ofAlgSpace M).X.toSchPseudofunctor ⟶
          νM.source.X.toSchPseudofunctor from ē.left) ≫
        (show νM.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
            νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M)
              MWhole.W).left)) ≅
        𝟙 (StackOver.ofAlgSpace M).X.toSchPseudofunctor))
    (hēProper : IsProperMorphismDMStacks hM
      ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
        νM.sourceWhole.isFiniteType⟩ ē) :
    ∀ (V : IntegralClosedSubstack (StackOver.ofAlgSpace M)),
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k →
      ∃ (j : {D : IntegralClosedSubstack νM.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (V' : IntegralClosedSubstack (StackOver.ofAlgSpace M))
        (r' : StackOver.Hom (j.1.W.toStackOver νM.source)
          (V'.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
        (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
            (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V') r' ∧
          Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
              V'.W.toStack.toSchPseudofunctor from r'.left) ≫
              (show V'.W.toStack.toSchPseudofunctor ⟶
                (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
                (V'.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
            (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
              (j.1.W.inclusionOver νM.source).left) ≫
              (show νM.source.X.toSchPseudofunctor ⟶
                (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
                (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
          @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
            {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
          HasCoarseDegree j.1 V' r' d') ∧
        V' = V := by
  intro V hVdim
  classical
  have hsource : IsDeligneMumford νM.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM.source :=
    ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
      νM.sourceWhole.isFiniteType⟩
  set pM : StackOver.Hom νM.source (StackOver.ofAlgSpace M) :=
    (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
      νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W) with hpMdef
  obtain ⟨Z, hZdim, hZcomp, _hZuniq, s, hsproper, hscompat, hsdense⟩ :=
    exists_unique_inverseImageComponent_of_isEquivalence hsource hM pM hpMEquiv ē
      hēEquiv hcomp hēProper k V hVdim.1 hVdim.2
  have hcontained : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T
        (((Pseudofunctor.StrongTrans.vcomp (Z.W.inclusionOver νM.source).left
          pM.left).app T).toFunctor.obj w) := by
    intro T w
    exact isContainedInInverseImage_apply hZcomp.1 T w.1 w.2
  set r' := Z.W.liftOver V.W pM hcontained with hr'def
  have hr'compat : Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from r'.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show Z.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
        (Z.W.inclusionOver νM.source).left) ≫
        (show νM.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from pM.left)) := by
    have key := ClosedSubstack.lift_comp_inclusion V.W
      (Pseudofunctor.StrongTrans.vcomp (Z.W.inclusionOver νM.source).left
        pM.left) hcontained
    exact ⟨eqToIso key⟩
  have hr'proper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties νM.source Z)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V) r' :=
    isProperMorphismDMStacks_of_closedSubstacks hsource hM pM
      (normalization_pushforward_proper (StackOver.ofAlgSpace M) MWhole νM)
      Z.W V.W (closedSubstack_inherits_stack_properties νM.source Z)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V) r' hr'compat
  have hr'dense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    have key : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj
            ((s.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩) =
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) := by
      intro a
      have iso1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        hr'compat.some (.mk (op a.S)))).app
        ((s.left.app ⟨op a.S⟩).toFunctor.obj a.x)
      have iso2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        hscompat.some (.mk (op a.S)))).app a.x
      have iso3 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        hcomp.some (.mk (op a.S)))).app
        (((V.W.inclusionOver (StackOver.ofAlgSpace M)).left.app
          ⟨op a.S⟩).toFunctor.obj a.x)
      have totaliso := iso1 ≪≫ (pM.left.app ⟨op a.S⟩).toFunctor.mapIso iso2 ≪≫ iso3
      apply ClosedSubstack.pointsMap_injective V.W
      apply Quot.sound
      refine ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
          ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.mapId
            (.mk (op a.S)))).app _ ≪≫ totaliso ≪≫
        (Cat.Hom.toNatIso
          ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.mapId
            (.mk (op a.S)))).symm.app _
    have huniv : ∀ y : dmFiniteTypeProperStacks.points V.W.toStack,
        y ∈ {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
      intro y
      induction y using Quot.ind with
      | _ a =>
        exact ⟨⟨a.S, a.isSpecOfField, (s.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩,
          (key a).symm⟩
    exact @Dense.mono _ (dmFiniteTypeProperStacks.pointsTopology _) _ _
      (fun y _ => huniv y)
      (@dense_univ _ (dmFiniteTypeProperStacks.pointsTopology _))
  obtain ⟨d', hd'⟩ := flatProperGenericCoarseDegreeExists Z V r' hr'proper hr'dense
  exact ⟨⟨Z, hZdim, hk⟩, V, r', d', ⟨hr'proper, hr'compat, hr'dense, hd'⟩, rfl⟩

end HodgeAtoms.Stack
