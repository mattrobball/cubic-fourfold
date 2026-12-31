module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Abstract image dichotomy for an integral closed substack under a morphism of stacks:
either no proper closed substack of the target contains the image, or there is a minimal
integral closed substack containing it (the reduced closure of the image of the generic
point). -/
@[blueprint "flat_pullback_normalized_divisor_component_image_dichotomy"]
theorem flat_pullback_normalized_divisor_component_image_dichotomy
    (K : Type u) [Field K] {S T : StackOver (Spec (CommRingCat.of K))}
    (hT : IsDeligneMumford T.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack T ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack T)
    (E : IntegralClosedSubstack S)
    (Twhole : IntegralClosedSubstack T) (hTwhole : Twhole.W.objects.prop = ⊤)
    (φ : (ClosedSubstack.toStackOver S E.W).X.toSchPseudofunctor ⟶
      T.X.toSchPseudofunctor) :
    (∀ V : ClosedSubstack T.X, V.objects.prop ≠ ⊤ →
      ¬ IsContainedInInverseImage φ V
        (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X)) ∨
    (∃ D : IntegralClosedSubstack T,
      IsContainedInInverseImage φ D.W
        (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X) ∧
      ∀ V : ClosedSubstack T.X, V ≤ D.W → V ≠ D.W →
        ¬ IsContainedInInverseImage φ V
          (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X)) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points E.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology E.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points T.X) :=
    dmFiniteTypeProperStacks.pointsTopology T.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver S E.W).X) :=
    dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver S E.W).X
  obtain ⟨η, hη⟩ := integral_points_generic E
  obtain ⟨F, hFcont, hFfield⟩ := stackPoints_map_continuous φ
  -- The closure of the image of the generic point of `E`.
  set y : dmFiniteTypeProperStacks.points T.X := F η with hy_def
  set Tset : Set (dmFiniteTypeProperStacks.points T.X) := closure {y} with hTset_def
  have hTclosed : IsClosed Tset := isClosed_closure
  have hTirr : IsIrreducible Tset := isIrreducible_iff_closure.mpr isIrreducible_singleton
  obtain ⟨D, hDfield⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible T hT Tset hTclosed hTirr
  have hηcl : closure ({η} : Set (dmFiniteTypeProperStacks.points E.W.toStack)) = Set.univ :=
    hη.def
  have hFimage : ∀ p : dmFiniteTypeProperStacks.points E.W.toStack, F p ∈ Tset := by
    intro p
    have hp : p ∈ closure ({η} : Set (dmFiniteTypeProperStacks.points E.W.toStack)) := by
      rw [hηcl]
      exact Set.mem_univ p
    have hspec : η ⤳ p := specializes_iff_mem_closure.mpr hp
    have hspec' := hspec.map hFcont
    have h2 : F p ∈ closure ({F η} : Set (dmFiniteTypeProperStacks.points T.X)) :=
      specializes_iff_mem_closure.mp hspec'
    exact h2
  -- Containment from field points.
  have hcont_of_field : ∀ (V : ClosedSubstack T.X),
      (∀ a : StackFieldPoint E.W.toStack.toSchPseudofunctor,
        V.objects.prop ⟨op a.S⟩ ((φ.app ⟨op a.S⟩).toFunctor.obj a.x)) →
      IsContainedInInverseImage φ V
        (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X) := by
    intro V hV
    rw [isContainedInInverseImage_iff]
    intro Ttest x _
    exact (inverseImage_prop_iff φ V.objects Ttest x).mpr
      (IntegralClosedSubstack.map_mem_of_fieldPoints E φ V hV Ttest x)
  have hcontD : IsContainedInInverseImage φ D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X) := by
    apply hcont_of_field
    intro a
    have hmem : (show dmFiniteTypeProperStacks.points T.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) ∈ Tset := by
      rw [← hFfield a]
      exact hFimage _
    exact (hDfield ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr hmem
  -- The points-map formula for a closed substack, on field-point representatives.
  have hpm : ∀ (V : ClosedSubstack T.X)
      (aV : StackFieldPoint V.toStack.toSchPseudofunctor),
      V.pointsMap (Quot.mk _ aV : dmFiniteTypeProperStacks.points V.toStack) =
        (show dmFiniteTypeProperStacks.points T.X from
          Quot.mk _ ⟨aV.S, aV.isSpecOfField, aV.x.obj⟩) := by
    intro V aV
    obtain ⟨S', hS', x'⟩ := aV
    rw [← ClosedSubstack.stackPointsMap_inclusionOver T V]
    show stackPointsMap (ClosedSubstack.inclusionOver T V).left
        (Quot.mk _ ⟨S', hS', x'⟩ :
          dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver T V).X) = _
    exact stackPointsMap_mk (ClosedSubstack.inclusionOver T V).left S' hS' x'
  -- A field point whose class lies in the range of `V.pointsMap` lies in `V`.
  have hfield_mem : ∀ (V : ClosedSubstack T.X)
      (a : StackFieldPoint T.X.toSchPseudofunctor),
      (show dmFiniteTypeProperStacks.points T.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range V.pointsMap →
      V.objects.prop ⟨op a.S⟩ a.x := by
    intro V a ha
    obtain ⟨pV, hpV⟩ := ha
    obtain ⟨aV, rfl⟩ := Quot.exists_rep pV
    exact V.mem_of_points_eq a ⟨aV.S, aV.isSpecOfField, aV.x.obj⟩
      (by rw [← hpV, hpm V aV]) aV.x.property
  -- The image point `y` lies in the range of any containing closed substack.
  have hy_mem : ∀ (V : ClosedSubstack T.X),
      IsContainedInInverseImage φ V
        (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X) →
      y ∈ Set.range V.pointsMap := by
    intro V hcontV
    obtain ⟨a0, ha0⟩ := Quot.exists_rep η
    have ha0V : V.objects.prop ⟨op a0.S⟩ ((φ.app ⟨op a0.S⟩).toFunctor.obj a0.x) := by
      have hle := (isContainedInInverseImage_iff φ V _).mp hcontV
      have htop : (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X).objects.prop
          ⟨op a0.S⟩ a0.x := by
        rw [ClosedSubstack.top_objects_prop]
        trivial
      have := hle ⟨op a0.S⟩ a0.x htop
      exact (inverseImage_prop_iff φ V.objects ⟨op a0.S⟩ a0.x).mp this
    refine ⟨Quot.mk _ ⟨a0.S, a0.isSpecOfField,
      ⟨(φ.app ⟨op a0.S⟩).toFunctor.obj a0.x, ha0V⟩⟩, ?_⟩
    rw [hpm V ⟨a0.S, a0.isSpecOfField,
      ⟨(φ.app ⟨op a0.S⟩).toFunctor.obj a0.x, ha0V⟩⟩]
    have h1 : F (Quot.mk _ a0 :
        dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver S E.W).X) =
        (show dmFiniteTypeProperStacks.points T.X from
          Quot.mk _ ⟨a0.S, a0.isSpecOfField, (φ.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) :=
      hFfield a0
    have h2 : y = F (Quot.mk _ a0 :
        dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver S E.W).X) := by
      rw [hy_def, ← ha0]
      rfl
    exact h1.symm.trans h2.symm
  have hTset_sub : ∀ (V : ClosedSubstack T.X),
      IsContainedInInverseImage φ V
        (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X) →
      Tset ⊆ Set.range V.pointsMap := by
    intro V hcontV
    exact closure_minimal (Set.singleton_subset_iff.mpr (hy_mem V hcontV))
      V.pointsMap_isClosed_range
  have hrange_of_le : ∀ (V : ClosedSubstack T.X), V ≤ D.W →
      Set.range V.pointsMap ⊆ Tset := by
    intro V hVD p hp
    obtain ⟨pV, rfl⟩ := hp
    obtain ⟨aV, rfl⟩ := Quot.exists_rep pV
    rw [hpm V aV]
    have hmemD : D.W.objects.prop ⟨op aV.S⟩ aV.x.obj :=
      ClosedSubstack.le_iff.mp hVD _ _ aV.x.property
    exact (hDfield ⟨aV.S, aV.isSpecOfField, aV.x.obj⟩).mp hmemD
  -- Minimality of `D`.
  have hmin : ∀ V : ClosedSubstack T.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage φ V
        (ClosedSubstack.top (ClosedSubstack.toStackOver S E.W).X) := by
    intro V hVD hneV hcontV
    apply hneV
    have hrange : Set.range V.pointsMap = Tset :=
      le_antisymm (hrange_of_le V hVD) (hTset_sub V hcontV)
    have hDV : D.W ≤ V := by
      rw [ClosedSubstack.le_iff]
      intro Ttest x hxD
      have hfield : ∀ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
          V.objects.prop ⟨op a.S⟩
            (((ClosedSubstack.inclusionOver T D.W).left.app ⟨op a.S⟩).toFunctor.obj a.x) := by
        intro a
        have hcl : (show dmFiniteTypeProperStacks.points T.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Tset :=
          (hDfield ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
        have hcl' : (show dmFiniteTypeProperStacks.points T.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Set.range V.pointsMap := by
          rw [hrange]
          exact hcl
        exact hfield_mem V ⟨a.S, a.isSpecOfField, a.x.obj⟩ hcl'
      exact IntegralClosedSubstack.map_mem_of_fieldPoints D
        (ClosedSubstack.inclusionOver T D.W).left V hfield Ttest ⟨x, hxD⟩
    exact le_antisymm hVD hDV
  by_cases hDtop : D.W.objects.prop = ⊤
  · -- Left case: `D` is the whole target, so no proper closed substack contains the image.
    refine Or.inl fun V hVne hcontV => hVne ?_
    have hTset_univ : Tset = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      obtain ⟨a, rfl⟩ := Quot.exists_rep p
      have hmem : D.W.objects.prop ⟨op a.S⟩ a.x := by
        rw [hDtop]
        trivial
      exact (hDfield a).mp hmem
    have hrange : Set.range V.pointsMap = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      have hp : p ∈ Tset := by rw [hTset_univ]; exact Set.mem_univ p
      exact hTset_sub V hcontV hp
    apply le_antisymm le_top
    intro Ttest x _
    have hfield : ∀ a : StackFieldPoint Twhole.W.toStack.toSchPseudofunctor,
        V.objects.prop ⟨op a.S⟩
          (((ClosedSubstack.inclusionOver T Twhole.W).left.app ⟨op a.S⟩).toFunctor.obj a.x) := by
      intro a
      have hcl : (show dmFiniteTypeProperStacks.points T.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Set.range V.pointsMap := by
        rw [hrange]
        exact Set.mem_univ _
      exact hfield_mem V ⟨a.S, a.isSpecOfField, a.x.obj⟩ hcl
    have hxwhole : Twhole.W.objects.prop Ttest x := by
      rw [hTwhole]
      trivial
    exact IntegralClosedSubstack.map_mem_of_fieldPoints Twhole
      (ClosedSubstack.inclusionOver T Twhole.W).left V hfield Ttest ⟨x, hxwhole⟩
  · exact Or.inr ⟨D, hcontD, hmin⟩

end HodgeAtoms.Stack
