module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.exists_finite_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.pushforward_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_component_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_component_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_generic_point
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

set_option quotPrecheck false in
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

variable {G : StackOver S}

/-- A point of the stack of a scheme over `ℂ` is the identity-chart point of a scheme point. -/
theorem exists_schemePoint (Z : Over S)
    (z : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :
    ∃ z0 : Z.left, StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) z0 = z :=
  (isHomeomorph_stackPointsOfScheme_id Z.left).bijective.surjective z

/-- A point of a finite scheme cover over the generic point of `V` is the class of a scheme
point of the cover scheme, and the reduced closure of that scheme point has the dimension
of `V`. -/
theorem exists_cycleComponent (hG : IsSeparatedDMFiniteType G)
    (Z : Over S) (p : StackOver.Hom (schemeOverAsStack Z) G)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack G Z p)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (hp : IsProperMorphismDMStacks hZ hG p)
    (V : IntegralClosedSubstack G)
    (z : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)
    (η : dmFiniteTypeProperStacks.points V.W.toStack)
    (hzmap : (Classical.choose (exists_continuous_points_map_mk p.left)) z =
      (Classical.choose (exists_continuous_points_map_mk (V.W.inclusionOver G).left)) η)
    (hηgeneric : @closure _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {η} = Set.univ) :
    ∃ z0 : Z.left,
      StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) z0 = z ∧
        topologicalKrullDim (AlgebraicGeometry.cycleComponent Z.left z0) = V.dimension := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
    dmFiniteTypeProperStacks.pointsTopology G.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology G.toOver.left
  obtain ⟨z0, hz0eq⟩ := exists_schemePoint Z z
  haveI : AlgebraicGeometry.IsSeparated Z.hom := hcover.2.2.2.1
  haveI : AlgebraicGeometry.LocallyOfFiniteType Z.hom := hcover.2.2.2.2.1
  haveI : AlgebraicGeometry.QuasiCompact Z.hom := hcover.2.2.2.2.2.1
  obtain ⟨Dint, eD, hDintdim, hDintincl⟩ :=
    exists_integralClosedSubstack_of_closedSubscheme (schemeStackOver_dm_ft Z)
      (AlgebraicGeometry.cycleComponentι Z.left z0)
  have hιmapD : ∀ y, Dint.W.pointsMap y =
      stackPointsMap (Dint.W.inclusionOver (schemeOverAsStack Z)).left y :=
    fun y => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver _ _) y).symm
  have hsurj_eD : Function.Surjective (stackPointsMap eD.hom.left) := by
    intro y
    refine ⟨stackPointsMap eD.inv.left y, ?_⟩
    have h : eD.inv.left.vcomp eD.hom.left =
        Pseudofunctor.StrongTrans.id _ :=
      congrArg CategoryTheory.Over.Hom.left (Iso.inv_hom_id eD)
    rw [← stackPointsMap_vcomp_apply, h]
    exact congrFun (stackPointsMap_id _) y
  have hid_eD : ∀ y, stackPointsMap eD.inv.left (stackPointsMap eD.hom.left y) = y := by
    intro y
    have h : eD.hom.left.vcomp eD.inv.left =
        Pseudofunctor.StrongTrans.id _ :=
      congrArg CategoryTheory.Over.Hom.left (Iso.hom_inv_id eD)
    rw [← stackPointsMap_vcomp_apply, h]
    exact congrFun (stackPointsMap_id _) y
  have hrange : (Set.range Dint.W.pointsMap :
        Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) =
      closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) := by
    have hcomp : Dint.W.pointsMap =
        stackPointsMap (schemeStackMap (AlgebraicGeometry.cycleComponentι Z.left z0)) ∘
          stackPointsMap eD.hom.left := by
      funext y
      have key := congrArg
        (fun τ => stackPointsMap τ (stackPointsMap eD.hom.left y)) hDintincl
      rw [stackPointsMap_vcomp_apply] at key
      exact (hιmapD y).trans
        ((congrArg (stackPointsMap (Dint.W.inclusionOver (schemeOverAsStack Z)).left)
          (hid_eD y)).symm.trans key)
    have hhomeo := isHomeomorph_stackPointsOfScheme_id Z.left
    have hrangeι : Set.range (stackPointsMap (schemeStackMap (AlgebraicGeometry.cycleComponentι Z.left z0))) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) ''
          Set.range (AlgebraicGeometry.cycleComponentι Z.left z0) :=
      range_stackPointsMap_schemeStackMap _
    have hrangeιZ : Set.range (AlgebraicGeometry.cycleComponentι Z.left z0) = closure {z0} := by
      have hι : Topology.IsClosedEmbedding (AlgebraicGeometry.cycleComponentι Z.left z0) :=
        AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding _
      have h2 := hι.closure_image_eq ({genericPoint (AlgebraicGeometry.cycleComponent Z.left z0)} :
          Set (AlgebraicGeometry.cycleComponent Z.left z0))
      rw [genericPoint_closure, Set.image_singleton,
        HodgeAtoms.Chow.cycleComponentι_genericPoint, Set.image_univ] at h2
      exact h2.symm
    have h3 := hhomeo.homeomorph.isClosedEmbedding.closure_image_eq ({z0} : Set Z.left)
    rw [Set.image_singleton] at h3
    have hfinal : Set.range (stackPointsMap (schemeStackMap (AlgebraicGeometry.cycleComponentι Z.left z0))) =
        closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) := by
      rw [hrangeι, hrangeιZ, ← hz0eq]
      exact h3.symm
    exact (congrArg Set.range hcomp).trans ((hsurj_eD.range_comp _).trans hfinal)
  have hDint : ∀ a : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor,
      Dint.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
          closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) := by
    intro a
    constructor
    · intro ha
      have hmem : (Quot.mk _ a : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) ∈
          Set.range Dint.W.pointsMap :=
        ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, ha⟩⟩,
          (hιmapD _).trans (stackPointsMap_mk _ a.S a.isSpecOfField _)⟩
      rw [← hrange]
      exact hmem
    · intro ha
      rw [← hrange] at ha
      obtain ⟨b, hb⟩ := ha
      obtain ⟨y, hy⟩ := Quot.exists_rep b
      have hab : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
            dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) =
          Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := by
        have h1 : Dint.W.pointsMap (show dmFiniteTypeProperStacks.points Dint.W.toStack from
              Quot.mk _ y) =
            Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ :=
          (hιmapD _).trans (stackPointsMap_mk _ y.S y.isSpecOfField y.x)
        exact (h1.symm.trans ((congrArg Dint.W.pointsMap hy).trans hb)).symm
      exact ClosedSubstack.mem_of_points_eq Dint.W a ⟨y.S, y.isSpecOfField, y.x.obj⟩ hab
        y.x.property
  have hle1 : Dint.dimension ≤ V.dimension :=
    finite_cover_component_dimension G hG Z p hcover hZ V Dint z η hDint hzmap hηgeneric
  let φD : StackInGroupoids.Hom Dint.W.toStack G.X :=
    Pseudofunctor.StrongTrans.vcomp (Dint.W.inclusionOver (schemeOverAsStack Z)).left p.left
  have hκmapV : ∀ y, V.W.pointsMap y =
      stackPointsMap (V.W.inclusionOver G).left y :=
    fun y => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver _ _) y).symm
  set Fp := Classical.choose (exists_continuous_points_map_mk p.left) with hFpdef
  have hFpcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X)
      (dmFiniteTypeProperStacks.pointsTopology G.X) Fp :=
    (Classical.choose_spec (exists_continuous_points_map_mk p.left)).1
  have hFpspec : ∀ b : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor,
      Fp (show dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩) =
        (show dmFiniteTypeProperStacks.points G.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, (p.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩) :=
    (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2
  have hFpmap : ∀ y, Fp y = stackPointsMap p.left y :=
    fun y => choose_exists_continuous_points_map_mk_eq p.left y
  have hFimap : ∀ y, (Classical.choose
        (exists_continuous_points_map_mk (V.W.inclusionOver G).left)) y =
      stackPointsMap (V.W.inclusionOver G).left y :=
    fun y => choose_exists_continuous_points_map_mk_eq (V.W.inclusionOver G).left y
  have hmemFD : ∀ a : StackFieldPoint Dint.W.toStack.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ ((φD.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    let aZ' : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField,
        ((Dint.W.inclusionOver (schemeOverAsStack Z)).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    have haZ'mem : (Quot.mk _ aZ' :
          dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) ∈
        closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) :=
      (hDint aZ').mp a.x.property
    have hsub : closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) ⊆
        Fp ⁻¹' closure ({Fp z} : Set (dmFiniteTypeProperStacks.points G.X)) :=
      closure_minimal (Set.singleton_subset_iff.mpr (subset_closure rfl))
        (isClosed_closure.preimage hFpcont)
    have himg : Fp (Quot.mk _ aZ') ∈
        closure ({Fp z} : Set (dmFiniteTypeProperStacks.points G.X)) := hsub haZ'mem
    have hFpz : Fp z ∈ Set.range V.W.pointsMap := by
      have h1 : Fp z = V.W.pointsMap η := by
        have e2 : stackPointsMap p.left z =
            stackPointsMap (V.W.inclusionOver G).left η := by
          rw [← hFpmap z, ← hFimap η]
          exact hzmap
        exact (hFpmap z).trans (e2.trans (hκmapV η).symm)
      rw [h1]
      exact ⟨η, rfl⟩
    have hclrange : closure ({Fp z} : Set (dmFiniteTypeProperStacks.points G.X)) ⊆
        Set.range V.W.pointsMap :=
      closure_minimal (Set.singleton_subset_iff.mpr hFpz) V.W.pointsMap_isClosed_range
    obtain ⟨b, hb⟩ := hclrange himg
    obtain ⟨y, hy⟩ := Quot.exists_rep b
    have hVspec : V.W.pointsMap (Quot.mk _ y) =
        (show dmFiniteTypeProperStacks.points G.X from
          Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩) :=
      (hκmapV _).trans (stackPointsMap_mk _ y.S y.isSpecOfField _)
    have hab : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (φD.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
          dmFiniteTypeProperStacks.points G.X) =
        Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := by
      have e0 : (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (φD.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            dmFiniteTypeProperStacks.points G.X) =
          Quot.mk _ ⟨aZ'.S, aZ'.isSpecOfField,
            (p.left.app ⟨op aZ'.S⟩).toFunctor.obj aZ'.x⟩ := rfl
      have e1 : Fp (Quot.mk _ aZ') =
          Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := by
        rw [← hb, ← hy]
        exact hVspec
      exact e0.trans ((hFpspec aZ').symm.trans e1)
    exact ClosedSubstack.mem_of_points_eq V.W
      ⟨a.S, a.isSpecOfField, (φD.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      ⟨y.S, y.isSpecOfField, y.x.obj⟩ hab y.x.property
  have hmemD := IntegralClosedSubstack.map_mem_of_fieldPoints Dint φD V.W hmemFD
  let rWZ := Dint.W.liftOver V.W p hmemD
  have hfacD := V.W.lift_comp_inclusion φD hmemD
  have hcommD : Nonempty (((show Dint.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from rWZ.left) ≫
      (show V.W.toStack.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
        (V.W.inclusionOver G).left)) ≅
    (show Dint.W.toStack.toSchPseudofunctor ⟶ (schemeOverAsStack Z).X.toSchPseudofunctor from
      (Dint.W.inclusionOver (schemeOverAsStack Z)).left) ≫
      (show (schemeOverAsStack Z).X.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
        p.left)) :=
    ⟨eqToIso hfacD⟩
  have hrWZproper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties (schemeOverAsStack Z) Dint)
      (closedSubstack_inherits_stack_properties G V) rWZ :=
    isProperMorphismDMStacks_of_closedSubstacks hZ hG p hp Dint.W V.W
      (closedSubstack_inherits_stack_properties (schemeOverAsStack Z) Dint)
      (closedSubstack_inherits_stack_properties G V) rWZ hcommD
  have hrWZdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint Dint.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (rWZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    obtain ⟨aD, haD⟩ : ∃ a : StackFieldPoint Dint.W.toStack.toSchPseudofunctor,
        (Quot.mk _ ⟨a.S, a.isSpecOfField,
          ((Dint.W.inclusionOver (schemeOverAsStack Z)).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) = z := by
      refine ⟨⟨(Quot.out z).S, (Quot.out z).isSpecOfField, ⟨(Quot.out z).x, ?_⟩⟩, ?_⟩
      · exact (hDint (Quot.out z)).mpr (by
          have hzz : (Quot.mk _ ⟨(Quot.out z).S, (Quot.out z).isSpecOfField, (Quot.out z).x⟩ :
              dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) = z := Quot.out_eq z
          rw [hzz]
          exact subset_closure rfl)
      · exact Quot.out_eq z
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have hclass : (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
          (rWZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩ :
          dmFiniteTypeProperStacks.points V.W.toStack) = η := by
      apply V.W.pointsMap_embedding.injective
      have ecanon := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (eqToIso hfacD) ⟨op aD.S⟩)).app aD.x
      have hfac_app : ((V.W.inclusionOver G).left.app ⟨op aD.S⟩).toFunctor.obj
            ((rWZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x) ≅
          (φD.app ⟨op aD.S⟩).toFunctor.obj aD.x :=
        ecanon.trans (Iso.refl _)
      have hfull :
          (G.X.toSchPseudofunctor.map (𝟙 aD.S).op.toLoc).toFunctor.obj
            ((rWZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj ≅
            (G.X.toSchPseudofunctor.map (𝟙 aD.S).op.toLoc).toFunctor.obj
              ((φD.app ⟨op aD.S⟩).toFunctor.obj aD.x) :=
        (Cat.Hom.toNatIso (G.X.toSchPseudofunctor.mapId ⟨op aD.S⟩)).app _ ≪≫
          hfac_app ≪≫ ((Cat.Hom.toNatIso (G.X.toSchPseudofunctor.mapId ⟨op aD.S⟩)).app _).symm
      have hcls : (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
            ((V.W.inclusionOver G).left.app ⟨op aD.S⟩).toFunctor.obj
              ((rWZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x)⟩ :
            dmFiniteTypeProperStacks.points G.X) =
          Quot.mk _ ⟨aD.S, aD.isSpecOfField, (φD.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩ :=
        Quot.sound ⟨aD.S, aD.isSpecOfField, 𝟙 _, 𝟙 _, ⟨hfull⟩⟩
      have hFpη : Fp z = V.W.pointsMap η := by
        have e2 : stackPointsMap p.left z =
            stackPointsMap (V.W.inclusionOver G).left η := by
          rw [← hFpmap z, ← hFimap η]
          exact hzmap
        exact (hFpmap z).trans (e2.trans (hκmapV η).symm)
      exact ((((hκmapV _).trans
          (stackPointsMap_mk (V.W.inclusionOver G).left aD.S aD.isSpecOfField
            ((rWZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x))).trans hcls).trans
        ((hFpspec ⟨aD.S, aD.isSpecOfField,
            ((Dint.W.inclusionOver (schemeOverAsStack Z)).left.app ⟨op aD.S⟩).toFunctor.obj
              aD.x⟩).symm.trans (congrArg Fp haD))).trans hFpη
    have hηmem : η ∈ {y | ∃ a : StackFieldPoint Dint.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (rWZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      ⟨aD, hclass.symm⟩
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have hScl : closure ({η} : Set (dmFiniteTypeProperStacks.points V.W.toStack)) ⊆
        closure {y | ∃ a : StackFieldPoint Dint.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (rWZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      closure_mono (Set.singleton_subset_iff.mpr hηmem)
    rw [hηgeneric] at hScl
    exact dense_iff_closure_eq.mpr ((hScl.antisymm (Set.subset_univ _)).symm)
  have hle2 : V.dimension ≤ Dint.dimension :=
    image_dimension_le Dint V rWZ hrWZproper hrWZdense
  exact ⟨z0, hz0eq, le_antisymm (by rw [← hDintdim]; exact hle1) (by rw [← hDintdim]; exact hle2)⟩

end HodgeAtoms.Stack
