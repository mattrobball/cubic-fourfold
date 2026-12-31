module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_converse

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Correspondence of divisors over a divisor of the coarse space: in the coarse package
for `S = W~` with coarse moduli space `(M, π)`, every `k`-dimensional integral closed
substack of `S` whose reduced image under `π` is a given `k`-dimensional integral closed
substack `V` of `M` (in the sense of `cyclePushforward_single_spec`) has a corresponding
`k`-dimensional integral closed substack of the normalization source `M~` of the whole
substack of `M` whose reduced image under `νM ∘ i` is also `V`, and conversely. This is
the normality of the coarse space `M` (a quotient of the normal stack `S` by finite
stabilizers), so that the normalization `νM` is an isomorphism and every codimension-one
point of `M` has a divisor of `M~` over it. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence"]
theorem coarseDivisor_correspondence {K : Type u} [Field K]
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
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole) :
    (∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V.W.toStackOver (StackOver.ofAlgSpace M))) (d : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V) r ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V r d) →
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
        V' = V) ∧
    (∀ (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V.W.toStackOver (StackOver.ofAlgSpace M))) (d : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V) r ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V r d) →
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k →
      ∃ (i : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (V' : IntegralClosedSubstack (StackOver.ofAlgSpace M))
        (r' : StackOver.Hom (i.1.W.toStackOver ν.source)
          (V'.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
        (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
            (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V') r' ∧
          Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
              V'.W.toStack.toSchPseudofunctor from r'.left) ≫
              (show V'.W.toStack.toSchPseudofunctor ⟶
                (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
                (V'.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
            (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
              (i.1.W.inclusionOver ν.source).left) ≫
              (show ν.source.X.toSchPseudofunctor ⟶
                (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
          @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
            {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
          HasCoarseDegree i.1 V' r' d') ∧
        V' = V) := by
  obtain ⟨ē, hēEquiv, hpMEquiv, hcomp, hēProper⟩ :=
    coarseDivisor_correspondence_equiv k hk W hW ν M π hM hCoarse hπ MWhole
      hMtop hMdim νM
  refine ⟨?_, ?_⟩
  · intro i V r d _ hVdim
    exact coarseDivisor_correspondence_forward k hk W hW ν M π hM hCoarse hπ
      MWhole hMtop hMdim νM ē hēEquiv hpMEquiv hcomp hēProper V hVdim
  · intro j V r d _ hVdim
    exact coarseDivisor_correspondence_converse k hk W hW ν M π hM hCoarse hπ
      V hVdim

end HodgeAtoms.Stack
