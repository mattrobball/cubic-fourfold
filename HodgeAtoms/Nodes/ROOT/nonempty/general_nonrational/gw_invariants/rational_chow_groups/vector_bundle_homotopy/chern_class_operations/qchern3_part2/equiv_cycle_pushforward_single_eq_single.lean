module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_eq_of_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.api.genericStabilizerOrder_eq_choose
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_functor_iso_of_vcomp_incl_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The restricted inverse of a dense factorization through an equivalence:
lifting `e` through `V` along the reduced image `Z`, objectwise by density
of `r` on points (field points of `Z` land in `closure (r-image)`, and `e`
sends that closure into `V` since `e ∘ ē ≅ 𝟙`). -/
private theorem exists_liftOver_of_dense {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (e : StackOver.Hom X Y) (ē : StackOver.Hom Y X)
    (hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor))
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (r : StackOver.Hom (V.W.toStackOver Y) (Z.W.toStackOver X))
    (hriso : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶
        Z.W.toStack.toSchPseudofunctor from r.left) ≫
        (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (Z.W.inclusionOver X).left)) ≅
      ((show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left))))
    (hrdense : @Dense (dmFiniteTypeProperStacks.points Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    ∃ s : StackOver.Hom (Z.W.toStackOver X) (V.W.toStackOver Y),
      Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
          V.W.toStack.toSchPseudofunctor from s.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (Z.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left))) := by
  have hmem_s : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
        (Z.W.inclusionOver X).left e.left).app T).toFunctor.obj z) := by
    intro T z
    refine IntegralClosedSubstack.map_mem_of_fieldPoints Z
      ((Z.W.inclusionOver X).left.vcomp e.left) V.W (fun a => ?_) T z
    change V.W.objects.prop ⟨op a.S⟩ ((e.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology X.toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology Y.toOver.left
    obtain ⟨ιZ, hιZ_emb, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
    obtain ⟨ιV, hιV_emb, hιV_mk⟩ := V.W.exists_isClosedEmbedding_points
    obtain ⟨ebar, hebar_cont, hebar_mk⟩ := exists_continuous_points_map_mk e.left
    have hzmem : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        dmFiniteTypeProperStacks.points Z.W.toStack) ∈
        closure {y | ∃ b : StackFieldPoint V.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} := by
      rw [hrdense.closure_eq]
      exact Set.mem_univ _
    have h1 : ιZ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        closure (ιZ '' {y | ∃ b : StackFieldPoint V.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) :=
      image_closure_subset_closure_image hιZ_emb.continuous ⟨_, hzmem, rfl⟩
    have h2 : ebar (ιZ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈
        closure (ebar '' (ιZ '' {y | ∃ b : StackFieldPoint V.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)})) :=
      image_closure_subset_closure_image hebar_cont ⟨_, h1, rfl⟩
    have hsub : ebar '' (ιZ '' {y | ∃ b : StackFieldPoint V.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) ⊆ Set.range ιV := by
      rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Quot.mk _ ⟨v.S, v.isSpecOfField, v.x⟩, ?_⟩
      have hpt : (Quot.mk _ ⟨v.S, v.isSpecOfField, (e.left.app ⟨op v.S⟩).toFunctor.obj
            ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x).obj⟩ :
          dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨v.S, v.isSpecOfField, v.x.obj⟩ := by
        refine Quot.sound ⟨v.S, v.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have hiso1 : ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x).obj ≅
            (ē.left.app ⟨op v.S⟩).toFunctor.obj v.x.obj := by
          let m : ((r.left.vcomp (Z.W.inclusionOver X).left).app ⟨op v.S⟩).toFunctor.obj v.x ⟶
              ((ē.left.app ⟨op v.S⟩).toFunctor.obj v.x.obj) :=
            (hriso.some.hom.as.app ⟨op v.S⟩).toNatTrans.app v.x
          have hm := (X.X.isGroupoid v.S).all_isIso m
          exact @asIso _ _ _ _ m hm
        have hiso2 : (e.left.app ⟨op v.S⟩).toFunctor.obj
            ((ē.left.app ⟨op v.S⟩).toFunctor.obj v.x.obj) ≅ v.x.obj := by
          let m : ((ē.left.vcomp e.left).app ⟨op v.S⟩).toFunctor.obj v.x.obj ⟶ v.x.obj :=
            (hcomp.some.hom.as.app ⟨op v.S⟩).toNatTrans.app v.x.obj
          have hm := (Y.X.isGroupoid v.S).all_isIso m
          exact @asIso _ _ _ _ m hm
        exact (Y.X.toSchPseudofunctor.map (𝟙 v.S).op.toLoc).toFunctor.mapIso
          ((e.left.app ⟨op v.S⟩).toFunctor.mapIso hiso1 ≪≫ hiso2)
      have e1 := hιV_mk ⟨v.S, v.isSpecOfField, v.x⟩
      have e2 := hebar_mk ⟨v.S, v.isSpecOfField,
        ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x).obj⟩
      have e3 := hιZ_mk ⟨v.S, v.isSpecOfField, (r.left.app ⟨op v.S⟩).toFunctor.obj v.x⟩
      exact e1.trans (hpt.symm.trans (e2.symm.trans (congrArg ebar e3.symm)))
    have hept : ebar (ιZ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈ Set.range ιV :=
      closure_minimal hsub hιV_emb.isClosed_range h2
    have heq : ebar (ιZ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) =
        Quot.mk _ ⟨a.S, a.isSpecOfField, (e.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :=
      (congrArg ebar (hιZ_mk ⟨a.S, a.isSpecOfField, a.x⟩)).trans
        (hebar_mk ⟨a.S, a.isSpecOfField, a.x.obj⟩)
    rw [heq] at hept
    obtain ⟨q, hq⟩ := hept
    induction q using Quot.ind with
    | mk va =>
      have hq2 : (Quot.mk _ ⟨va.S, va.isSpecOfField, va.x.obj⟩ :
          dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨a.S, a.isSpecOfField, (e.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :=
        (hιV_mk va).symm.trans hq
      exact ClosedSubstack.mem_of_points_eq V.W
        ⟨a.S, a.isSpecOfField, (e.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩
        ⟨va.S, va.isSpecOfField, va.x.obj⟩ hq2.symm va.x.property
  exact ⟨Z.W.liftOver V.W e hmem_s, ⟨eqToIso (V.W.lift_comp_inclusion
    ((Z.W.inclusionOver X).left.vcomp e.left) hmem_s)⟩⟩

/-- Fact (c) : for a fibrewise equivalence `e : X ⟶ Y` over a field with inverse
equivalence `ē` satisfying `ē ≫ e ≅ 𝟙`, if `Z` is the reduced image of an
integral closed substack `V` of `Y` of dimension `m ≥ 0` under `ē` (witnessed
by a proper morphism `r : V ⟶ Z` with dense image on points whose composite
with the inclusion of `Z` is isomorphic to the inclusion of `V` followed by
`ē`), and `Z` also has dimension `m`, then the proper pushforward of the basis
cycle `[V]` along `ē` is the basis cycle `[Z]`: the coarse degree of `r`
times the ratio of generic stabilizer orders `e(Z) / e(V)` is `1`.

This is a missing lemma for `equiv_flat_pullback_basis_eq_pushforward_single`;
see its node. By `cyclePushforward_single_spec` the pushforward is
`d · e(Z) / e(V) · [Z]` for the coarse degree `d` of `r` once
`reducedImage_unique` identifies the reduced image with `Z`. The coarse
degree is `1`: restricting `e` to `Z` gives a morphism `Z ⟶ V` inverse to
`r` up to 2-isomorphism, and `HasCoarseDegree.comp` together with
`HasCoarseDegree.eq_one_of_comp_inclusion` forces `d = 1` for a morphism with
a quasi-inverse. The stabilizer ratio is `1` because `r` is a fibrewise
equivalence (quasi-inverse the restriction `s : Z ⟶ V` of `e`, constructed
here by lifting through `V` along `e`: objectwise by density of `r` on
points, since `e ∘ ē ≅ 𝟙` on `Y`), so `V` and `Z` have the same generic
stabilizer order: the defining open for `e(V)` composes with `r` to a
defining open for `e(Z)` (`genericStabilizerOrder_existsUnique` uniqueness),
using that fibres of an equivalence induce isomorphisms on automorphism
groups. -/
@[blueprint "equiv_cycle_pushforward_single_eq_single"]
theorem cyclePushforward_single_eq_single_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (ē : StackOver.Hom Y X) (hēEquiv : ē.left.IsFiberwiseEquiv)
    (hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor))
    (hēProper : IsProperMorphismDMStacks hY hX ē)
    (m : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
    (Z : IntegralClosedSubstack X)
    (hZdim : Z.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (r : StackOver.Hom (V.W.toStackOver Y) (Z.W.toStackOver X))
    (hrProper : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties Y V)
      (closedSubstack_inherits_stack_properties X Z) r)
    (hriso : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from
        r.left) ≫
        (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (Z.W.inclusionOver X).left)) ≅
      ((show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left))))
    (hrdense : @Dense (dmFiniteTypeProperStacks.points Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    cyclePushforward hY hX ē hēProper m (Finsupp.single ⟨V, hV, hm⟩ 1) =
      Finsupp.single ⟨Z, hZdim, hm⟩ 1 := by
  classical
  -- The other composite `e ≫ ē ≅ 𝟙`, by uniqueness of right inverses.
  have heApp : ∀ S : Scheme.{u}, (e.left.app (.mk (op S))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp heEquiv
  haveI : ∀ a : LocallyDiscrete (Scheme.{u})ᵒᵖ, (e.left.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with | mk b =>
    cases b with | op S => exact heApp S
  obtain ⟨E, hEhom⟩ : ∃ E : Bicategory.Equivalence X.X.toSchPseudofunctor
      Y.X.toSchPseudofunctor, E.hom = e.left :=
    ⟨e.left.equivalenceOfIsEquivalence,
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := e.left)⟩
  have hcomp' : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left) ≫ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left)) ≅ 𝟙 X.X.toSchPseudofunctor) := by
    have hēinv : (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≅ E.inv := by
      calc (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left)
          ≅ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              ē.left) ≫ 𝟙 X.X.toSchPseudofunctor := (Bicategory.rightUnitor _).symm
        _ ≅ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              ē.left) ≫ (E.hom ≫ E.inv) := Bicategory.whiskerLeftIso _ E.unit
        _ ≅ ((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
              e.left)) ≫ E.inv := by
            rw [hEhom]
            exact ((CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u}) _ _ _)).symm
        _ ≅ (𝟙 Y.X.toSchPseudofunctor) ≫ E.inv :=
            Bicategory.whiskerRightIso hcomp.some _
        _ ≅ E.inv := Bicategory.leftUnitor _
    refine ⟨?_⟩
    calc (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left) ≫
          (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left)
        ≅ E.hom ≫ E.inv := by
          rw [hEhom]
          exact Bicategory.whiskerLeftIso _ hēinv
      _ ≅ 𝟙 X.X.toSchPseudofunctor := E.unit.symm
  -- The single-spec pushforward formula, with reduced image identified as `Z`.
  obtain ⟨Z₀, r₀, d₀, _hr₀proper, hr₀iso, hr₀dense, hdeg₀, hpush, -⟩ :=
    cyclePushforward_single_spec hY hX ē hēProper m ⟨V, hV, hm⟩
  have hZZ : Z₀ = Z :=
    reducedImage_unique V Z₀ Z r₀ r ⟨hr₀iso.some.trans hriso.some.symm⟩ hr₀dense hrdense
  subst Z₀
  -- The restricted inverse `s : Z ⟶ V` over `e`, by lifting through `V`.
  obtain ⟨s, hsiso⟩ := exists_liftOver_of_dense e ē hcomp V Z r hriso hrdense
  have hA1 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((r.left.vcomp s.left).vcomp (V.W.inclusionOver Y).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (V.W.inclusionOver Y).left)) := by
    letI : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r.left s.left (V.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        r.left hsiso.some) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r.left (Z.W.inclusionOver X).left e.left).symm ≪≫
      (CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hriso.some e.left) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left ē.left e.left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left hcomp.some) ≪≫
      (CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left).symm
  have hA2 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((s.left.vcomp r.left).vcomp (Z.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (Z.W.inclusionOver X).left)) := by
    letI : Category (Pseudofunctor.StrongTrans Z.W.toStack.toSchPseudofunctor
        X.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        s.left r.left (Z.W.inclusionOver X).left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        s.left hriso.some) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        s.left (V.W.inclusionOver Y).left ē.left).symm ≪≫
      (CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hsiso.some ē.left) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left e.left ē.left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left hcomp'.some) ≪≫
      (CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left) ≪≫
      (CategoryTheory.Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left).symm
  have hrEquiv : r.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA1 T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso Z.W hA2 T
      exact Functor.IsEquivalence.mk' (s.left.app ⟨op T⟩).toFunctor η1.symm η2
  have hsEquiv : s.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff s.left).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA1 T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso Z.W hA2 T
      exact Functor.IsEquivalence.mk' (r.left.app ⟨op T⟩).toFunctor η2.symm η1
  -- Coarse-degree existence for proper dense morphisms, via compatible opens.
  have hexists : ∀ {A B : StackOver (Spec (CommRingCat.of K))} {W' : IntegralClosedSubstack A}
      {V' : IntegralClosedSubstack B} (q : StackOver.Hom (W'.W.toStackOver A) (V'.W.toStackOver B)),
      IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties A W')
        (closedSubstack_inherits_stack_properties B V') q →
      @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ a : StackFieldPoint W'.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} →
      ∃ d : ℕ, HasCoarseDegree W' V' q d := by
    intro A B W' V' q hp hd
    let D := compatibleDenseAffineOpens W' V' q hp hd
    let U := Classical.choose D
    let Wd := Classical.choose (Classical.choose_spec D)
    let g : U ⟶ Wd := Classical.choose (Classical.choose_spec (Classical.choose_spec D))
    have hU : AlgebraicGeometry.IsIntegral U :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).1
    have hWd : AlgebraicGeometry.IsIntegral Wd :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.1
    have hg : IsDominant g :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.2.1
    obtain ⟨_, _, _, f, jA, jB, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))
    letI := hU
    letI := hWd
    letI := hg
    letI : Algebra Wd.functionField U.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    exact ⟨Module.finrank Wd.functionField U.functionField, U, Wd, g, hU, hWd, hg, f, jA, jB,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩
  -- Density of `s` and of `t = r ≫ s` on points, from the fibre isomorphisms.
  have hsDense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (s.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro q
    apply subset_closure
    induction q using Quot.ind with
    | mk b =>
      refine ⟨⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩, ?_⟩
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA1 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫
        (η1.app b.x).symm ≪≫
        ((Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  let t : StackOver.Hom (V.W.toStackOver Y) (V.W.toStackOver Y) :=
    Over.homMk (r.left ≫ s.left) (by rw [Category.assoc, Over.w s, Over.w r])
  have htEquiv : t.left.IsFiberwiseEquiv := hrEquiv.comp hsEquiv
  have htDense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (t.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro q
    apply subset_closure
    induction q using Quot.ind with
    | mk b =>
      refine ⟨b, ?_⟩
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA1 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫
        (η1.app b.x).symm ≪≫
        ((Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  obtain ⟨bdeg, hsdeg⟩ := hexists s
    (equiv_isProper_flat_pureDimensionZero (closedSubstack_inherits_stack_properties X Z)
      (closedSubstack_inherits_stack_properties Y V) s hsEquiv).1 hsDense
  obtain ⟨cdeg, htdeg⟩ := hexists t
    (equiv_isProper_flat_pureDimensionZero (closedSubstack_inherits_stack_properties Y V)
      (closedSubstack_inherits_stack_properties Y V) t htEquiv).1 htDense
  have hA1r₀ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((r₀.left.vcomp s.left).vcomp (V.W.inclusionOver Y).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (V.W.inclusionOver Y).left)) := by
    letI : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r₀.left s.left (V.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        r₀.left hsiso.some) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r₀.left (Z.W.inclusionOver X).left e.left).symm ≪≫
      (CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hr₀iso.some e.left) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left ē.left e.left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left hcomp.some) ≪≫
      (CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left).symm
  have hcomm : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from t.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show V.W.toStack.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from
          r₀.left) ≫ (show Z.W.toStack.toSchPseudofunctor ⟶
          V.W.toStack.toSchPseudofunctor from s.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left))) := by
    letI : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (Iso.refl _) ≪≫ hA1.some ≪≫ hA1r₀.some.symm ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r₀.left s.left (V.W.inclusionOver Y).left)
  have hmul : cdeg = d₀ * bdeg := by
    refine HasCoarseDegree.comp ?_ hdeg₀ hsdeg htdeg
    exact hcomm
  have htcomm : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from t.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (V.W.inclusionOver Y).left)) := by
    refine ⟨?_⟩
    calc (show V.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          t.left) ≫ (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)
        ≅ (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (r.left.vcomp s.left).vcomp (V.W.inclusionOver Y).left) := Iso.refl _
      _ ≅ (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (Pseudofunctor.StrongTrans.id _).vcomp (V.W.inclusionOver Y).left) := hA1.some
      _ ≅ (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left) :=
          Bicategory.leftUnitor (show V.W.toStack.toSchPseudofunctor ⟶
            Y.X.toSchPseudofunctor from (V.W.inclusionOver Y).left)
  have hd1 : d₀ = 1 := by
    have hc1 : cdeg = 1 := HasCoarseDegree.eq_one_of_comp_inclusion htcomm htdeg
    have hprod : d₀ * bdeg = 1 := hmul.symm.trans hc1
    have hdvd : d₀ ∣ 1 := ⟨bdeg, hprod.symm⟩
    have hdle : d₀ ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    rcases d₀ with _ | d₀
    · simp at hprod
    · omega
  -- Stabilizer orders agree, transferring the defining open along `r`.
  have hexp : genericStabilizerOrder X Z = genericStabilizerOrder Y V :=
    genericStabilizerOrder_eq_of_equiv V Z r s hrEquiv hsEquiv hA2
  rw [hpush ⟨hZdim, hm⟩]
  congr 1
  rw [hd1, hexp]
  simp [ne_of_gt (genericStabilizerOrder_pos Y V)]


end HodgeAtoms.Stack
