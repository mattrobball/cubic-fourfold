module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
public import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

universe u

/-- The fundamental Chow class of a closed substack is the proper pushforward of a rational
Chow class on the substack (existence only; the class comes from its fundamental cycle). -/
theorem exists_chowProperPushforward_eq_closedSubstackFundamentalChowClass
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (hX :
      IsSeparatedDMFiniteType X)
    (Q : ClosedSubstack X.X) (hQ : IsSeparatedDMFiniteType (Q.toStackOver X))
    (hi : IsProperMorphismDMStacks hQ hX (Q.inclusionOver X)) (d : ℤ) :
    ∃ c : rationalChowGroup (Q.toStackOver X).X d,
      chowProperPushforward K d hQ hX (Q.inclusionOver X) hi c =
        closedSubstackFundamentalChowClass X hX Q d := by
  classical
  obtain ⟨hZ, hU, hiLoc, hj, hjdim, hjopen, hseq⟩ := chowLocalizationSequence X Q hX
  obtain ⟨hdesc, hrest⟩ := hseq d
  obtain ⟨-, -, hchowExact, -⟩ := hrest
  let U := (Q.openComplement X).1
  let j := (Q.openComplement X).2
  have hgeo : ∀ Y : IntegralClosedSubstack U, Nonempty (GeometricPoint Y.W.toStack) := by
    intro Y
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Y.W.toStack
    have hpts : Nonempty (dmFiniteTypeProperStacks.points Y.W.toStack) :=
      Y.irreducible.toNonempty
    rw [dmFiniteTypeProperStacks_points_eq_stackPoints] at hpts
    obtain ⟨pt⟩ := hpts
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint Y.W.toStack h).false pt
  have hno : ∀ Y : IntegralClosedSubstack U, ¬ Y.W ≤ Q.inverseImage j.left := by
    intro Y hle
    obtain ⟨pt⟩ := hgeo Y
    letI : Field pt.K := pt.instField
    let T : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op (Spec (CommRingCat.of pt.K))⟩
    let idObj : (schemeStack (Spec (CommRingCat.of pt.K))).toSchPseudofunctor.obj T :=
      ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩
    let y : Y.W.toStack.toSchPseudofunctor.obj T :=
      (pt.point.app T).toFunctor.obj idObj
    have hEY : (Q.inverseImage j.left).objects.prop T y.obj :=
      (ClosedSubstack.le_iff.mp hle) T y.obj y.property
    have hQincl : Q.objects.prop T y.obj.obj := by
      have h := (ClosedSubstack.mem_inverseImage_iff Q j.left T y.obj).mp hEY
      exact h
    have hnotP : ¬ Q.objects.prop T
        ((X.X.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of pt.K))).op.toLoc).toFunctor.obj
          y.obj.obj) :=
      y.obj.property pt.K (𝟙 (Spec (CommRingCat.of pt.K)))
    let F := X.X.toSchPseudofunctor
    have hnot' : ¬ Q.objects.prop T ((F.map (𝟙 T)).toFunctor.obj y.obj.obj) := hnotP
    haveI : (Q.objects.prop T).IsClosedUnderIsomorphisms :=
      Q.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    have hiso : y.obj.obj ≅ (F.map (𝟙 T)).toFunctor.obj y.obj.obj :=
      (Cat.Hom.toNatIso (F.mapId T)).symm.app y.obj.obj
    exact hnot' (CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso hiso hQincl)
  have hzero_general : ∀ {C : StackOver (Spec (CommRingCat.of K))}
      (hC : IsSeparatedDMFiniteType C) (E : ClosedSubstack C.X) (e : ℤ),
      (∀ Y : IntegralClosedSubstack C, ¬ Y.W ≤ E) →
      closedSubstackFundamentalChowClass C hC E e = 0 := by
    intro C hC E e hnoE
    let α := (closedSubstackFundamentalCycle_existsUnique C hC E e).exists.choose
    have hα : IsClosedSubstackFundamentalCycle C hC E e α :=
      (closedSubstackFundamentalCycle_existsUnique C hC E e).exists.choose_spec
    have hα_zero : α = 0 := by
      ext Z
      apply (hα Z).2
      intro hmax
      exact False.elim (hnoE Z.1 hmax.1)
    change (rationalChowQuotientComparison C hC e).exists.choose
      (Submodule.Quotient.mk α) = 0
    rw [hα_zero]
    simp
  let E := Q.inverseImage j.left
  have hZeroU : closedSubstackFundamentalChowClass U hU E (d + ((0 : ℕ) : ℤ)) = 0 :=
    hzero_general hU E (d + ((0 : ℕ) : ℤ)) hno
  let x := closedSubstackFundamentalChowClass X hX Q d
  have hcastapply : ∀ {a b : ℤ} (e : a = b)
      (Fmap : rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup U.X a)
      (y : rationalChowGroup X.X d),
      (cast (congrArg (fun e => rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup U.X e) e) Fmap) y =
        rationalChowReindex e (Fmap y) := by
    intro a b e Fmap y
    subst e
    rw [rationalChowReindex_rfl]
    rfl
  have hxrestrict : cast (congrArg
      (fun e => rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup U.X e)
      (Int.add_zero d))
      (rationalChowFlatPullback hU hX j hj 0 hjdim d) x = 0 := by
    rw [hcastapply (e := Int.add_zero d)
      (Fmap := rationalChowFlatPullback hU hX j hj 0 hjdim d) (y := x)]
    rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hU hX j hj hjdim Q]
    change rationalChowReindex (Int.add_zero d)
      (closedSubstackFundamentalChowClass U hU E (d + ((0 : ℕ) : ℤ))) = 0
    rw [hZeroU]
    simp
  obtain ⟨c, hc⟩ := (hchowExact x).mp hxrestrict
  refine ⟨c, ?_⟩
  change chowProperPushforward K d hQ hX (Q.inclusionOver X) hi c = x
  rw [chowProperPushforward_def]
  exact hc

end HodgeAtoms
