module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_eq_of_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_functor_iso_of_vcomp_incl_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `q : X ⟶ Y` of separated finite-type Deligne–Mumford stacks over a field `K`
with a closed-immersion section `s : Y ⟶ X` (`s ≫ q ≅ 𝟙 Y`) whose essential image is a closed
substack `D`, and an integral closed substack `W` of `Y` of dimension `k ≥ 0`, the reduced image
`V` of `W` under `s` is an integral closed substack of `X` of dimension `k`, contained in `D` and
in `q⁻¹(W)` with objects precisely those of `D` mapping into `W` under `q`, fibrewise equivalent
to `W` via `s`, and satisfying `s_*[W] = [V]` on rational `k`-cycles. -/
theorem section_case_pushforward_image
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y)
    (s : StackOver.Hom Y X)
    (hsection : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from s.left) ≫
      (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from q.left)) ≅
      𝟙 Y.X.toSchPseudofunctor))
    (hs_ci : IsClosedImmersion s.left)
    (hs_prop : IsProperMorphismDMStacks hY hX s)
    (D : ClosedSubstack X.X)
    (hD : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      D.objects.prop ⟨op T⟩ x ↔
        ∃ y : Y.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (W : IntegralClosedSubstack Y) (k : ℤ)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k) :
    ∃ (V : IntegralClosedSubstack X)
      (r : StackOver.Hom (W.W.toStackOver Y) (V.W.toStackOver X))
      (hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞)),
      r.left.IsFiberwiseEquiv ∧
      Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (V.W.inclusionOver X).left)) ≅
        ((show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (W.W.inclusionOver Y).left) ≫
          (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from s.left))) ∧
      IsContainedInInverseImage q.left W.W V.W ∧
      V.W ≤ D ∧
      (∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
        V.W.objects.prop ⟨op T⟩ x ↔
          D.objects.prop ⟨op T⟩ x ∧
            W.W.objects.prop ⟨op T⟩ ((q.left.app ⟨op T⟩).toFunctor.obj x)) ∧
      cyclePushforward hY hX s hs_prop k (Finsupp.single ⟨W, hW, hk⟩ 1) =
        Finsupp.single ⟨V, hVdim, hk⟩ 1 := by
  classical
  have prop_of_iso : ∀ {E : StackInGroupoids.{u}} (C : ClosedSubstack E)
      {T : LocallyDiscrete Scheme.{u}ᵒᵖ} {x y : E.toSchPseudofunctor.obj T},
      (x ≅ y) → C.objects.prop T x → C.objects.prop T y := by
    intro E C T x y i hx
    have := C.isClosedUnderIsomorphisms
    have := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
      (P := C.objects) T
    exact (C.objects.prop T).prop_of_iso i hx
  obtain ⟨V, r, d, _hrProper, hriso, hrdense, hdeg, hpush, -⟩ :=
    cyclePushforward_single_spec hY hX s hs_prop k ⟨W, hW, hk⟩
  -- Step 1: `q` maps `V` into `W`, giving `IsContainedInInverseImage q.left W.W V.W` and `qV : V ⟶ W`.
  have hmem_q : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : V.W.toStack.toSchPseudofunctor.obj T),
      W.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
        (V.W.inclusionOver X).left q.left).app T).toFunctor.obj z) := by
    intro T z
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V
      ((V.W.inclusionOver X).left.vcomp q.left) W.W (fun a => ?_) T z
    change W.W.objects.prop ⟨op a.S⟩ ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology X.toOver.left
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology Y.toOver.left
    obtain ⟨ιV, hιV_emb, hιV_mk⟩ := V.W.exists_isClosedEmbedding_points
    obtain ⟨ιW, hιW_emb, hιW_mk⟩ := W.W.exists_isClosedEmbedding_points
    obtain ⟨qbar, hqbar_cont, hqbar_mk⟩ := exists_continuous_points_map_mk q.left
    have hzmem : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        dmFiniteTypeProperStacks.points V.W.toStack) ∈
        closure {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} := by
      rw [hrdense.closure_eq]
      exact Set.mem_univ _
    have h1 : ιV (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        closure (ιV '' {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) :=
      image_closure_subset_closure_image hιV_emb.continuous ⟨_, hzmem, rfl⟩
    have h2 : qbar (ιV (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈
        closure (qbar '' (ιV '' {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)})) :=
      image_closure_subset_closure_image hqbar_cont ⟨_, h1, rfl⟩
    have hsub : qbar '' (ιV '' {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) ⊆ Set.range ιW := by
      rintro _ ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Quot.mk _ ⟨w.S, w.isSpecOfField, w.x⟩, ?_⟩
      have hpt : (Quot.mk _ ⟨w.S, w.isSpecOfField, (q.left.app ⟨op w.S⟩).toFunctor.obj
            ((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj⟩ :
          dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨w.S, w.isSpecOfField, w.x.obj⟩ := by
        refine Quot.sound ⟨w.S, w.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have hiso1 : ((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj ≅
            (s.left.app ⟨op w.S⟩).toFunctor.obj w.x.obj := by
          let m : ((r.left.vcomp (V.W.inclusionOver X).left).app ⟨op w.S⟩).toFunctor.obj w.x ⟶
              ((s.left.app ⟨op w.S⟩).toFunctor.obj w.x.obj) :=
            (hriso.some.hom.as.app ⟨op w.S⟩).toNatTrans.app w.x
          exact @asIso _ _ _ _ m ((X.X.isGroupoid w.S).all_isIso m)
        have hiso2 : (q.left.app ⟨op w.S⟩).toFunctor.obj
            ((s.left.app ⟨op w.S⟩).toFunctor.obj w.x.obj) ≅ w.x.obj := by
          let m : ((s.left.vcomp q.left).app ⟨op w.S⟩).toFunctor.obj w.x.obj ⟶ w.x.obj :=
            (hsection.some.hom.as.app ⟨op w.S⟩).toNatTrans.app w.x.obj
          exact @asIso _ _ _ _ m ((Y.X.isGroupoid w.S).all_isIso m)
        exact (Y.X.toSchPseudofunctor.map (𝟙 w.S).op.toLoc).toFunctor.mapIso
          ((q.left.app ⟨op w.S⟩).toFunctor.mapIso hiso1 ≪≫ hiso2)
      have e1 := hιW_mk ⟨w.S, w.isSpecOfField, w.x⟩
      have e2 := hqbar_mk ⟨w.S, w.isSpecOfField,
        ((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj⟩
      have e3 := hιV_mk ⟨w.S, w.isSpecOfField, (r.left.app ⟨op w.S⟩).toFunctor.obj w.x⟩
      exact e1.trans (hpt.symm.trans (e2.symm.trans (congrArg qbar e3.symm)))
    have hept : qbar (ιV (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈ Set.range ιW :=
      closure_minimal hsub hιW_emb.isClosed_range h2
    have heq : qbar (ιV (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) =
        Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :=
      (congrArg qbar (hιV_mk ⟨a.S, a.isSpecOfField, a.x⟩)).trans
        (hqbar_mk ⟨a.S, a.isSpecOfField, a.x.obj⟩)
    rw [heq] at hept
    obtain ⟨p, hp⟩ := hept
    induction p using Quot.ind with
    | mk wa =>
      have hp2 : (Quot.mk _ ⟨wa.S, wa.isSpecOfField, wa.x.obj⟩ :
          dmFiniteTypeProperStacks.points Y.X) =
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :=
        (hιW_mk wa).symm.trans hp
      exact ClosedSubstack.mem_of_points_eq W.W
        ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩
        ⟨wa.S, wa.isSpecOfField, wa.x.obj⟩ hp2.symm wa.x.property
  have hInInv : IsContainedInInverseImage q.left W.W V.W :=
    (isContainedInInverseImage_iff q.left W.W V.W).mpr fun T x hx => hmem_q T ⟨x, hx⟩
  let qV : StackOver.Hom (V.W.toStackOver X) (W.W.toStackOver Y) :=
    V.W.liftOver W.W q hmem_q
  have hqViso : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶
        W.W.toStack.toSchPseudofunctor from qV.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (W.W.inclusionOver Y).left)) ≅
      ((show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from q.left))) :=
    ⟨eqToIso (W.W.lift_comp_inclusion ((V.W.inclusionOver X).left.vcomp q.left) hmem_q)⟩
  -- Step 2: `V.W ≤ D`.
  have hmem_D : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : V.W.toStack.toSchPseudofunctor.obj T),
      D.objects.prop T (((V.W.inclusionOver X).left.app T).toFunctor.obj z) := by
    intro T z
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V
      (V.W.inclusionOver X).left D (fun a => ?_) T z
    change D.objects.prop ⟨op a.S⟩ a.x.obj
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points D.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D.toStack
    obtain ⟨ιV, hιV_emb, hιV_mk⟩ := V.W.exists_isClosedEmbedding_points
    obtain ⟨ιD, hιD_emb, hιD_mk⟩ := D.exists_isClosedEmbedding_points
    have hzmem : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        dmFiniteTypeProperStacks.points V.W.toStack) ∈
        closure {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} := by
      rw [hrdense.closure_eq]
      exact Set.mem_univ _
    have h1 : ιV (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        closure (ιV '' {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) :=
      image_closure_subset_closure_image hιV_emb.continuous ⟨_, hzmem, rfl⟩
    have hsub : ιV '' {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} ⊆ Set.range ιD := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      have hiso1 : ((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj ≅
          (s.left.app ⟨op w.S⟩).toFunctor.obj w.x.obj := by
        let m : ((r.left.vcomp (V.W.inclusionOver X).left).app ⟨op w.S⟩).toFunctor.obj w.x ⟶
            ((s.left.app ⟨op w.S⟩).toFunctor.obj w.x.obj) :=
          (hriso.some.hom.as.app ⟨op w.S⟩).toNatTrans.app w.x
        exact @asIso _ _ _ _ m ((X.X.isGroupoid w.S).all_isIso m)
      have hwD : D.objects.prop ⟨op w.S⟩ ((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj :=
        (hD w.S _).mpr ⟨w.x.obj, ⟨hiso1.symm⟩⟩
      refine ⟨Quot.mk _ ⟨w.S, w.isSpecOfField,
        ⟨((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj, hwD⟩⟩, ?_⟩
      exact (hιD_mk ⟨w.S, w.isSpecOfField,
        ⟨((r.left.app ⟨op w.S⟩).toFunctor.obj w.x).obj, hwD⟩⟩).trans
        (hιV_mk ⟨w.S, w.isSpecOfField, (r.left.app ⟨op w.S⟩).toFunctor.obj w.x⟩).symm
    have hept : ιV (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range ιD :=
      closure_minimal hsub hιD_emb.isClosed_range h1
    rw [hιV_mk] at hept
    obtain ⟨p, hp⟩ := hept
    induction p using Quot.ind with
    | mk da =>
      have hp2 : (Quot.mk _ ⟨da.S, da.isSpecOfField, da.x.obj⟩ :
          dmFiniteTypeProperStacks.points X.X) =
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :=
        (hιD_mk da).symm.trans hp
      exact ClosedSubstack.mem_of_points_eq D
        ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨da.S, da.isSpecOfField, da.x.obj⟩ hp2.symm da.x.property
  have hVleD : V.W ≤ D := fun T x hx => hmem_D T ⟨x, hx⟩
  -- Step 3: Exact characterization of `V.W.objects.prop` as `D ∩ q⁻¹(W)`.
  have hVchar : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      V.W.objects.prop ⟨op T⟩ x ↔
        D.objects.prop ⟨op T⟩ x ∧
          W.W.objects.prop ⟨op T⟩ ((q.left.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    constructor
    · intro hx
      exact ⟨hVleD ⟨op T⟩ x hx, hmem_q ⟨op T⟩ ⟨x, hx⟩⟩
    · rintro ⟨hxD, hxW⟩
      obtain ⟨y, ⟨ey⟩⟩ := (hD T x).mp hxD
      have hqsy : (q.left.app ⟨op T⟩).toFunctor.obj ((s.left.app ⟨op T⟩).toFunctor.obj y) ≅ y := by
        let m : ((s.left.vcomp q.left).app ⟨op T⟩).toFunctor.obj y ⟶ y :=
          (hsection.some.hom.as.app ⟨op T⟩).toNatTrans.app y
        exact @asIso _ _ _ _ m ((Y.X.isGroupoid T).all_isIso m)
      have hyW : W.W.objects.prop ⟨op T⟩ y :=
        prop_of_iso W.W (((q.left.app ⟨op T⟩).toFunctor.mapIso ey.symm) ≪≫ hqsy) hxW
      let yW : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩ := ⟨y, hyW⟩
      have hry : ((r.left.app ⟨op T⟩).toFunctor.obj yW).obj ≅
          (s.left.app ⟨op T⟩).toFunctor.obj y := by
        let m : ((r.left.vcomp (V.W.inclusionOver X).left).app ⟨op T⟩).toFunctor.obj yW ⟶
            ((s.left.app ⟨op T⟩).toFunctor.obj y) :=
          (hriso.some.hom.as.app ⟨op T⟩).toNatTrans.app yW
        exact @asIso _ _ _ _ m ((X.X.isGroupoid T).all_isIso m)
      exact prop_of_iso V.W (hry ≪≫ ey) ((r.left.app ⟨op T⟩).toFunctor.obj yW).property
  -- Step 4: `r ≫ qV ≅ 𝟙 W` (after composing with `incl_W`) and `r` is a fibrewise equivalence.
  have hA1 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((r.left.vcomp qV.left).vcomp (W.W.inclusionOver Y).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (W.W.inclusionOver Y).left)) := by
    let : Category (Pseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r.left qV.left (W.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        r.left hqViso.some) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r.left (V.W.inclusionOver X).left q.left).symm ≪≫
      (CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hriso.some q.left) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        (W.W.inclusionOver Y).left s.left q.left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (W.W.inclusionOver Y).left hsection.some) ≪≫
      (CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (W.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (W.W.inclusionOver Y).left).symm
  have hrEquiv : r.left.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mpr fun T => ?_
    obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso W.W hA1 T
    have hη1 : (r.left.app ⟨op T⟩).toFunctor ⋙ (qV.left.app ⟨op T⟩).toFunctor ≅
        𝟭 (W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) := η1
    have hFaith : (r.left.app ⟨op T⟩).toFunctor.Faithful := ⟨fun {a b} f g hfg => by
      have h1 := congrArg (qV.left.app ⟨op T⟩).toFunctor.map hfg
      have h2 := hη1.hom.naturality f
      have h3 := hη1.hom.naturality g
      change (qV.left.app ⟨op T⟩).toFunctor.map ((r.left.app ⟨op T⟩).toFunctor.map f) ≫
        hη1.hom.app b = hη1.hom.app a ≫ f at h2
      change (qV.left.app ⟨op T⟩).toFunctor.map ((r.left.app ⟨op T⟩).toFunctor.map g) ≫
        hη1.hom.app b = hη1.hom.app a ≫ g at h3
      exact (cancel_epi (hη1.hom.app a)).mp
        (h2.symm.trans ((congrArg (· ≫ hη1.hom.app b) h1).trans h3))⟩
    have hFull : (r.left.app ⟨op T⟩).toFunctor.Full := by
      have : (s.left.app ⟨op T⟩).toFunctor.Full :=
        (isClosedImmersion_fibrewise_fullyFaithful s.left hs_ci T).2
      have : ((W.W.inclusionOver Y).left.app ⟨op T⟩).toFunctor.Full :=
        ObjectProperty.full_ι (W.W.objects.prop ⟨op T⟩)
      have : ((V.W.inclusionOver X).left.app ⟨op T⟩).toFunctor.Faithful :=
        ObjectProperty.faithful_ι (V.W.objects.prop ⟨op T⟩)
      let eT : (r.left.app ⟨op T⟩).toFunctor ⋙ ((V.W.inclusionOver X).left.app ⟨op T⟩).toFunctor ≅
          ((W.W.inclusionOver Y).left.app ⟨op T⟩).toFunctor ⋙ (s.left.app ⟨op T⟩).toFunctor :=
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hriso.some ⟨op T⟩)
      have : ((r.left.app ⟨op T⟩).toFunctor ⋙
          ((V.W.inclusionOver X).left.app ⟨op T⟩).toFunctor).Full :=
        Functor.Full.of_iso eT.symm
      exact Functor.Full.of_comp_faithful (r.left.app ⟨op T⟩).toFunctor
        ((V.W.inclusionOver X).left.app ⟨op T⟩).toFunctor
    have hEss : (r.left.app ⟨op T⟩).toFunctor.EssSurj := by
      refine ⟨fun x => ?_⟩
      obtain ⟨hxD, hxW⟩ := (hVchar T x.obj).mp x.property
      obtain ⟨y, ⟨ey⟩⟩ := (hD T x.obj).mp hxD
      have hqsy : (q.left.app ⟨op T⟩).toFunctor.obj ((s.left.app ⟨op T⟩).toFunctor.obj y) ≅ y := by
        let m : ((s.left.vcomp q.left).app ⟨op T⟩).toFunctor.obj y ⟶ y :=
          (hsection.some.hom.as.app ⟨op T⟩).toNatTrans.app y
        exact @asIso _ _ _ _ m ((Y.X.isGroupoid T).all_isIso m)
      have hyW : W.W.objects.prop ⟨op T⟩ y :=
        prop_of_iso W.W (((q.left.app ⟨op T⟩).toFunctor.mapIso ey.symm) ≪≫ hqsy) hxW
      let yW : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩ := ⟨y, hyW⟩
      have hry : ((r.left.app ⟨op T⟩).toFunctor.obj yW).obj ≅
          (s.left.app ⟨op T⟩).toFunctor.obj y := by
        let m : ((r.left.vcomp (V.W.inclusionOver X).left).app ⟨op T⟩).toFunctor.obj yW ⟶
            ((s.left.app ⟨op T⟩).toFunctor.obj y) :=
          (hriso.some.hom.as.app ⟨op T⟩).toNatTrans.app yW
        exact @asIso _ _ _ _ m ((X.X.isGroupoid T).all_isIso m)
      exact ⟨yW, ⟨(V.W.objects.prop ⟨op T⟩).fullyFaithfulι.preimageIso (hry ≪≫ ey)⟩⟩
    exact { faithful := hFaith, full := hFull, essSurj := hEss }
  -- Step 5: `qV` is a quasi-inverse of `r` as a strong transformation, hence `qV` is also a
  -- fibrewise equivalence and `qV ≫ r ≅ 𝟙 V`.
  have hrApp : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (r.left.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with | mk b =>
    cases b with | op T =>
      exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mp hrEquiv T
  let := hrApp
  let E : Bicategory.Equivalence W.W.toStack.toSchPseudofunctor V.W.toStack.toSchPseudofunctor :=
    r.left.equivalenceOfIsEquivalence
  have hEhom : E.hom = r.left :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := r.left)
  have hrqV_id : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (r.left.vcomp qV.left) (Pseudofunctor.StrongTrans.id W.W.toStack.toSchPseudofunctor) :=
    iso_of_vcomp_inclusion_iso W.W hA1.some
  have hqV_Einv : @Iso _ Pseudofunctor.StrongTrans.homCategory qV.left E.inv := by
    let : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        W.W.toStack.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    calc (show V.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from qV.left)
        ≅ 𝟙 V.W.toStack.toSchPseudofunctor ≫ qV.left := (Bicategory.leftUnitor _).symm
      _ ≅ (E.inv ≫ E.hom) ≫ qV.left := Bicategory.whiskerRightIso E.counit.symm qV.left
      _ ≅ E.inv ≫ (E.hom ≫ qV.left) :=
          CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u}) _ _ _
      _ ≅ E.inv ≫ 𝟙 W.W.toStack.toSchPseudofunctor := by
          rw [hEhom]
          exact Bicategory.whiskerLeftIso E.inv hrqV_id
      _ ≅ E.inv := Bicategory.rightUnitor _
  have hqVr_id : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (qV.left.vcomp r.left) (Pseudofunctor.StrongTrans.id V.W.toStack.toSchPseudofunctor) := by
    let : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        V.W.toStack.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    calc (show V.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          qV.left.vcomp r.left)
        ≅ E.inv ≫ E.hom := by
          rw [hEhom]
          exact Bicategory.whiskerRightIso hqV_Einv
            (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from r.left)
      _ ≅ 𝟙 V.W.toStack.toSchPseudofunctor := E.counit
  have hA2 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((qV.left.vcomp r.left).vcomp (V.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (V.W.inclusionOver X).left)) :=
    ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hqVr_id (V.W.inclusionOver X).left⟩
  have hqVEquiv : qV.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff qV.left).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso W.W hA1 T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA2 T
      exact Functor.IsEquivalence.mk' (r.left.app ⟨op T⟩).toFunctor η2.symm η1
  -- Step 6: `V.dimension = W.dimension = k` via the homeomorphism on point spaces.
  have hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    obtain ⟨rbar, hrbar_cont, hrbar_mk⟩ := exists_continuous_points_map_mk r.left
    obtain ⟨qbar, hqbar_cont, hqbar_mk⟩ := exists_continuous_points_map_mk qV.left
    have hLeftInv : Function.LeftInverse qbar rbar := by
      intro z
      induction z using Quot.ind with
      | mk b =>
        rw [hrbar_mk b, hqbar_mk ⟨b.S, b.isSpecOfField,
          (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩]
        obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso W.W hA1 b.S
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
            (.mk (op b.S)))).app _ ≪≫
          η1.app b.x ≪≫
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
            (.mk (op b.S)))).app _).symm
    have hRightInv : Function.RightInverse qbar rbar := by
      intro z
      induction z using Quot.ind with
      | mk b =>
        rw [hqbar_mk b, hrbar_mk ⟨b.S, b.isSpecOfField,
          (qV.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩]
        obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA2 b.S
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
            (.mk (op b.S)))).app _ ≪≫
          η2.app b.x ≪≫
          ((Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
            (.mk (op b.S)))).app _).symm
    let eHomeo : dmFiniteTypeProperStacks.points W.W.toStack ≃ₜ
        dmFiniteTypeProperStacks.points V.W.toStack :=
      { toFun := rbar
        invFun := qbar
        left_inv := hLeftInv
        right_inv := hRightInv
        continuous_toFun := hrbar_cont
        continuous_invFun := hqbar_cont }
    have hWpts := integralClosedSubstack_points_dimension Y W
    have hVpts := integralClosedSubstack_points_dimension X V
    have hkrull : topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) =
        topologicalKrullDim (dmFiniteTypeProperStacks.points V.W.toStack) :=
      IsHomeomorph.topologicalKrullDim_eq eHomeo eHomeo.isHomeomorph
    rw [← hVpts, ← hkrull, hWpts, hW]
  -- Step 7: Compute `cyclePushforward` on `single W 1`: coarse degree 1 and equal generic
  -- stabilizer order.
  have hexists : ∀ {A B : StackOver (Spec (CommRingCat.of K))} {W' : IntegralClosedSubstack A}
      {V' : IntegralClosedSubstack B} (f : StackOver.Hom (W'.W.toStackOver A) (V'.W.toStackOver B)),
      IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties A W')
        (closedSubstack_inherits_stack_properties B V') f →
      @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ a : StackFieldPoint W'.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} →
      ∃ m : ℕ, HasCoarseDegree W' V' f m := by
    intro A B W' V' f hp hd
    let C := compatibleDenseAffineOpens W' V' f hp hd
    let U := Classical.choose C
    let Wd := Classical.choose (Classical.choose_spec C)
    let g : U ⟶ Wd := Classical.choose (Classical.choose_spec (Classical.choose_spec C))
    have hU : AlgebraicGeometry.IsIntegral U :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec C))).1
    have hWd : AlgebraicGeometry.IsIntegral Wd :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec C))).2.1
    have hg : IsDominant g :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec C))).2.2.1
    obtain ⟨_, _, _, φ, jA, jB, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec C))
    let := hU
    let := hWd
    let := hg
    let : Algebra Wd.functionField U.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    exact ⟨Module.finrank Wd.functionField U.functionField, U, Wd, g, hU, hWd, hg, φ, jA, jB,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩
  have hqVDense : @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (qV.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro p
    apply subset_closure
    induction p using Quot.ind with
    | mk b =>
      refine ⟨⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩, ?_⟩
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso W.W hA1 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫
        (η1.app b.x).symm ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  let t : StackOver.Hom (W.W.toStackOver Y) (W.W.toStackOver Y) :=
    Over.homMk (r.left ≫ qV.left) (by rw [Category.assoc, Over.w qV, Over.w r])
  have htEquiv : t.left.IsFiberwiseEquiv := hrEquiv.comp hqVEquiv
  have htDense : @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (t.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro p
    apply subset_closure
    induction p using Quot.ind with
    | mk b =>
      refine ⟨b, ?_⟩
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso W.W hA1 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫
        (η1.app b.x).symm ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  obtain ⟨bdeg, hqVdeg⟩ := hexists qV
    (equiv_isProper_flat_pureDimensionZero (closedSubstack_inherits_stack_properties X V)
      (closedSubstack_inherits_stack_properties Y W) qV hqVEquiv).1 hqVDense
  obtain ⟨cdeg, htdeg⟩ := hexists t
    (equiv_isProper_flat_pureDimensionZero (closedSubstack_inherits_stack_properties Y W)
      (closedSubstack_inherits_stack_properties Y W) t htEquiv).1 htDense
  have hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶
        W.W.toStack.toSchPseudofunctor from t.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (W.W.inclusionOver Y).left)) ≅
      ((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          r.left) ≫ (show V.W.toStack.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from qV.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (W.W.inclusionOver Y).left))) :=
    ⟨CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
      r.left qV.left (W.W.inclusionOver Y).left⟩
  have hmul : cdeg = d * bdeg := HasCoarseDegree.comp hcomm hdeg hqVdeg htdeg
  have htcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶
        W.W.toStack.toSchPseudofunctor from t.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (W.W.inclusionOver Y).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (W.W.inclusionOver Y).left)) :=
    ⟨hA1.some ≪≫ Bicategory.leftUnitor (show W.W.toStack.toSchPseudofunctor ⟶
      Y.X.toSchPseudofunctor from (W.W.inclusionOver Y).left)⟩
  have hd1 : d = 1 := by
    have hc1 : cdeg = 1 := HasCoarseDegree.eq_one_of_comp_inclusion htcomm htdeg
    have hprod : d * bdeg = 1 := hmul.symm.trans hc1
    have hdvd : d ∣ 1 := ⟨bdeg, hprod.symm⟩
    have hdle : d ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    rcases d with _ | d
    · simp at hprod
    · omega
  have hexp : genericStabilizerOrder X V = genericStabilizerOrder Y W :=
    genericStabilizerOrder_eq_of_equiv W V r qV hrEquiv hqVEquiv hA2
  refine ⟨V, r, hVdim, hrEquiv, hriso, hInInv, hVleD, hVchar, ?_⟩
  rw [hpush ⟨hVdim, hk⟩]
  congr 1
  rw [hd1, hexp]
  simp [ne_of_gt (genericStabilizerOrder_pos Y W)]

end HodgeAtoms.Stack
