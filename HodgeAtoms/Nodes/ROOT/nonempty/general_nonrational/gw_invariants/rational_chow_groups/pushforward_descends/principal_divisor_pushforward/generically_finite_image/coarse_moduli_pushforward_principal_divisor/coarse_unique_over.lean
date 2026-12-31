module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv_coarse_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv_whole_normal_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Uniqueness of a divisor over a given divisor of the coarse space: in the coarse package
for `S = W~` with coarse moduli space `(M, π)`, at most one `k`-dimensional integral closed
substack of `S` has a given `k`-dimensional integral closed substack `V` of `M` as its
reduced image under `π` (in the sense of `cyclePushforward_single_spec`: a proper morphism
to `V` with dense image on points, compatible with `π`, of coarse degree `d`), and at
most one `k`-dimensional integral closed substack of the normalization source `M~` of the
whole substack of `M` has `V` as its reduced image under `νM ∘ i`. This is the
connectedness of the pullback of `S` to the strict henselization of `M` at the generic
point of `V`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_unique_over"]
theorem coarseDivisor_unique_over {K : Type u} [Field K]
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
    (∀ (i₁ i₂ : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r₁ : StackOver.Hom (i₁.1.W.toStackOver ν.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d₁ : ℕ)
      (r₂ : StackOver.Hom (i₂.1.W.toStackOver ν.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d₂ : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i₁.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r₁ ∧
        Nonempty (((show i₁.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i₁.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i₁.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint i₁.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i₁.1 V₁ r₁ d₁) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i₂.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r₂ ∧
        Nonempty (((show i₂.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i₂.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i₂.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint i₂.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₂.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i₂.1 V₂ r₂ d₂) →
      V₁ = V₂ → i₁ = i₂) ∧
    (∀ (j₁ j₂ : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r₁ : StackOver.Hom (j₁.1.W.toStackOver νM.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d₁ : ℕ)
      (r₂ : StackOver.Hom (j₂.1.W.toStackOver νM.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d₂ : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j₁.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r₁ ∧
        Nonempty (((show j₁.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j₁.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j₁.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint j₁.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j₁.1 V₁ r₁ d₁) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j₂.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r₂ ∧
        Nonempty (((show j₂.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j₂.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j₂.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint j₂.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₂.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j₂.1 V₂ r₂ d₂) →
      V₁ = V₂ → j₁ = j₂) ∧
    (∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r₁ : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d₁ : ℕ)
      (r₂ : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d₂ : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r₁ ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V₁ r₁ d₁) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r₂ ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₂.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V₂ r₂ d₂) →
      V₁ = V₂) ∧
    (∀ (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r₁ : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d₁ : ℕ)
      (r₂ : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d₂ : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r₁ ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V₁ r₁ d₁) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r₂ ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r₂.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V₂ r₂ d₂) →
      V₁ = V₂) := by
  have hsurj {B : Scheme.{u}} {S T : StackOver B}
      (D : IntegralClosedSubstack S) (V : IntegralClosedSubstack T)
      (r : StackOver.Hom (D.W.toStackOver S) (V.W.toStackOver T))
      (hp : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S D)
        (closedSubstack_inherits_stack_properties T V) r)
      (hd : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
      Function.Surjective (stackPointsMap r.left) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (D.W.toStackOver S).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver T).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hd' : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (Set.range (stackPointsMap r.left)) := by
      have heq : Set.range (stackPointsMap r.left) =
          {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          induction x using Quot.ind with
          | mk a => exact ⟨⟨a.S, a.isSpecOfField, a.x⟩, (stackPointsMap_mk r.left a.S a.isSpecOfField a.x)⟩
        · rintro ⟨a, rfl⟩
          exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, stackPointsMap_mk r.left a.S a.isSpecOfField a.x⟩
      exact heq.symm ▸ hd
    have hc : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (Set.range (stackPointsMap r.left)) := by
      have hc' := (isClosedMap_stackPointsMap_of_isProper
        (closedSubstack_inherits_stack_properties S D)
        (closedSubstack_inherits_stack_properties T V) r hp) Set.univ isClosed_univ
      change @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (stackPointsMap r.left '' Set.univ) at hc'
      rw [Set.image_univ] at hc'
      exact hc' 
    exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd'.closure_eq)
  have hidentify {B : Scheme.{u}} {S T : StackOver B}
      (q : StackOver.Hom S T) (hq : Function.Injective (stackPointsMap q.left))
      (D E : IntegralClosedSubstack S) (V : IntegralClosedSubstack T)
      (r : StackOver.Hom (D.W.toStackOver S) (V.W.toStackOver T))
      (s : StackOver.Hom (E.W.toStackOver S) (V.W.toStackOver T))
      (hr : Function.Surjective (stackPointsMap r.left))
      (hs : Function.Surjective (stackPointsMap s.left))
      (hcr : stackPointsMap q.left ∘ D.W.pointsMap = V.W.pointsMap ∘ stackPointsMap r.left)
      (hcs : stackPointsMap q.left ∘ E.W.pointsMap = V.W.pointsMap ∘ stackPointsMap s.left) :
      D = E := by
    apply integralClosedSubstack_eq_of_W_eq
    apply integralClosedCarrier_eq_of_pointRange
    apply Set.Subset.antisymm
    · rintro x ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hs (stackPointsMap r.left a)
      refine ⟨b, hq ?_⟩
      exact ((congrFun hcs b).trans (congrArg V.W.pointsMap hb)).trans (congrFun hcr a).symm
    · rintro x ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := hr (stackPointsMap s.left b)
      refine ⟨a, hq ?_⟩
      exact ((congrFun hcr a).trans (congrArg V.W.pointsMap ha)).trans (congrFun hcs b).symm
  have hcomm {B : Scheme.{u}} {S T : StackOver B}
      (q : StackOver.Hom S T) (D : IntegralClosedSubstack S) (V : IntegralClosedSubstack T)
      (r : StackOver.Hom (D.W.toStackOver S) (V.W.toStackOver T))
      (e : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor from (V.W.inclusionOver T).left)) ≅
        (show D.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from (D.W.inclusionOver S).left) ≫ q.left)) :
      stackPointsMap q.left ∘ D.W.pointsMap = V.W.pointsMap ∘ stackPointsMap r.left := by
    obtain ⟨e⟩ := e
    have h₁ := stackPointsMap_comp_of_iso r.left (V.W.inclusionOver T).left
      ((D.W.inclusionOver S).left ≫ q.left) e
    have h₂ := stackPointsMap_comp_of_iso (D.W.inclusionOver S).left q.left
      ((D.W.inclusionOver S).left ≫ q.left) (Iso.refl _)
    rw [ClosedSubstack.stackPointsMap_inclusionOver] at h₁ h₂
    exact h₂.trans h₁.symm
  have hπinj : Function.Injective (stackPointsMap π.left) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph_overBase ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated ν.sourceWhole.isFiniteType
      M.left π.left hCoarse
    have heq : stackPointsMap π.left = e := by
      funext x
      induction x using Quot.ind with
      | mk a =>
        exact (stackPointsMap_mk π.left a.S a.isSpecOfField a.x).trans
          (he ⟨a.S, a.isSpecOfField, a.x⟩).symm
    exact fun a b h => e.injective ((congrFun heq a).symm.trans (h.trans (congrFun heq b)))
  let q : StackOver.Hom νM.source (StackOver.ofAlgSpace M) :=
    (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
      νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W)
  have hqinj : Function.Injective (stackPointsMap q.left) := by
    have hn := coarseDivisor_coarse_normal ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      ν.normal M π hM hCoarse
    obtain ⟨_, _, hq, _, _⟩ := coarseDivisor_whole_normal_equiv hM MWhole hMtop νM hn
    apply stackPointsMap_injective_of_fullyFaithful q.left
    intro U
    letI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff q.left).mp hq U
    exact Functor.FullyFaithful.ofFullyFaithful _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ V₁ V₂ r₁ d₁ r₂ d₂ h₁ h₂ hV
    subst V₂
    apply Subtype.ext
    exact hidentify π hπinj i₁.1 i₂.1 V₁ r₁ r₂
      (hsurj i₁.1 V₁ r₁ h₁.1 h₁.2.2.1) (hsurj i₂.1 V₁ r₂ h₂.1 h₂.2.2.1)
      (hcomm π i₁.1 V₁ r₁ h₁.2.1) (hcomm π i₂.1 V₁ r₂ h₂.2.1)
  · intro j₁ j₂ V₁ V₂ r₁ d₁ r₂ d₂ h₁ h₂ hV
    subst V₂
    apply Subtype.ext
    exact hidentify q hqinj j₁.1 j₂.1 V₁ r₁ r₂
      (hsurj j₁.1 V₁ r₁ h₁.1 h₁.2.2.1) (hsurj j₂.1 V₁ r₂ h₂.1 h₂.2.2.1)
      (hcomm q j₁.1 V₁ r₁ h₁.2.1) (hcomm q j₂.1 V₁ r₂ h₂.2.1)
  · intro i V₁ V₂ r₁ d₁ r₂ d₂ h₁ h₂
    obtain ⟨e₁⟩ := h₁.2.1
    obtain ⟨e₂⟩ := h₂.2.1
    exact reducedImage_unique i.1 V₁ V₂ r₁ r₂ ⟨e₁.trans e₂.symm⟩ h₁.2.2.1 h₂.2.2.1
  · intro j V₁ V₂ r₁ d₁ r₂ d₂ h₁ h₂
    obtain ⟨e₁⟩ := h₁.2.1
    obtain ⟨e₂⟩ := h₂.2.1
    exact reducedImage_unique j.1 V₁ V₂ r₁ r₂ ⟨e₁.trans e₂.symm⟩ h₁.2.2.1 h₂.2.2.1

end HodgeAtoms.Stack
