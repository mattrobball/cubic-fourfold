module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

set_option quotPrecheck false in
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)

variable {G : StackOver S}

/-- A proper morphism from a projective variety to `G` whose generic point maps to the
generic point of `V` factors through `V` as a proper morphism with dense field-point image. -/
theorem exists_factor (hG : IsSeparatedDMFiniteType G)
    (T : Over S) [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left]
    [IsProjective T.hom] (hT : StackOver.Hom Rep(T) G)
    (hpT : IsProperMorphismDMStacks (schemeStackOver_dm_ft T) hG hT)
    (e : ℕ)
    (w : {W : IntegralClosedSubstack Rep(T) //
      W.dimension = WithBot.some (Int.toNat (e : ℤ) : ℕ∞) ∧ 0 ≤ (e : ℤ)})
    (hclw : closure ({(StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor)
          (genericPoint T.left))} : Set (StackPoints (schemeStack T.left))) =
        (Set.range w.1.W.pointsMap : Set (StackPoints (schemeStack T.left))))
    (V : IntegralClosedSubstack G)
    (hcl : closure ({StackPoints.ofScheme hT.left (genericPoint T.left)} :
        Set (StackPoints G.X)) =
      (Set.range V.W.pointsMap : Set (StackPoints G.X))) :
    ∃ r : StackOver.Hom (w.1.W.toStackOver Rep(T)) (V.W.toStackOver G),
      IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties Rep(T) w.1)
        (closedSubstack_inherits_stack_properties G V) r ∧
      Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
            (V.W.inclusionOver G).left)) ≅
        (show w.1.W.toStack.toSchPseudofunctor ⟶ Rep(T).X.toSchPseudofunctor from
          (w.1.W.inclusionOver Rep(T)).left) ≫
          (show Rep(T).X.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from hT.left)) ∧
      @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
    dmFiniteTypeProperStacks.pointsTopology G.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Rep(T).X) :=
    dmFiniteTypeProperStacks.pointsTopology Rep(T).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology G.toOver.left
  set ξ := StackPoints.ofScheme hT.left (genericPoint T.left) with hξdef
  change closure ({ξ} : Set (dmFiniteTypeProperStacks.points G.X)) =
    Set.range V.W.pointsMap at hcl
  set γT := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor)
    (genericPoint T.left) with hγdef
  have hκmap : ∀ z, V.W.pointsMap z =
      stackPointsMap (V.W.inclusionOver G).left z :=
    fun z => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver _ _) z).symm
  have hιmap : ∀ z, w.1.W.pointsMap z =
      stackPointsMap (w.1.W.inclusionOver Rep(T)).left z :=
    fun z => (congrFun (ClosedSubstack.stackPointsMap_inclusionOver _ _) z).symm
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver G).X) :=
    dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver G).X
  obtain ⟨η, hηgeneric⟩ : ∃ η : dmFiniteTypeProperStacks.points V.W.toStack,
      IsGenericPoint η Set.univ :=
    field_stack_generic_point (V.W.toStackOver G)
      (closedSubstack_inherits_stack_properties G V) V.irreducible
  have hηcl : closure ({η} : Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
      Set.univ := hηgeneric.def
  have hξeq : ξ = V.W.pointsMap η := by
    obtain ⟨ηξ, hηξ⟩ : ξ ∈ Set.range V.W.pointsMap := hcl ▸ subset_closure rfl
    have hgen : closure ({ηξ} : Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
        Set.univ := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
        dmFiniteTypeProperStacks.pointsTopology G.X
      have hκ : Topology.IsClosedEmbedding V.W.pointsMap :=
        ⟨V.W.pointsMap_embedding, V.W.pointsMap_isClosed_range⟩
      have h1 := hκ.closure_image_eq {ηξ}
      rw [Set.image_singleton, hηξ] at h1
      have h1' : V.W.pointsMap '' closure ({ηξ} :
            Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
          V.W.pointsMap '' Set.univ :=
        h1.symm.trans (hcl.trans Set.image_univ.symm)
      exact Set.image_injective.mpr hκ.injective h1'
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    haveI : T0Space (dmFiniteTypeProperStacks.points V.W.toStack) :=
      integralClosedSubstack_points_t0Space hG V
    have hηeq : ηξ = η :=
      (inseparable_iff_closure_eq.mpr (by rw [hgen, hηcl])).eq
    rw [← hηξ, hηeq]
  let φ : StackInGroupoids.Hom w.1.W.toStack G.X :=
    Pseudofunctor.StrongTrans.vcomp (w.1.W.inclusionOver Rep(T)).left hT.left
  set F := Classical.choose (exists_continuous_points_map_mk hT.left) with hFdef
  have hFcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Rep(T).X)
      (dmFiniteTypeProperStacks.pointsTopology G.X) F :=
    (Classical.choose_spec (exists_continuous_points_map_mk hT.left)).1
  have hFspec : ∀ b : StackFieldPoint Rep(T).X.toSchPseudofunctor,
      F (show dmFiniteTypeProperStacks.points Rep(T).X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩) =
        (show dmFiniteTypeProperStacks.points G.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, (hT.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩) :=
    (Classical.choose_spec (exists_continuous_points_map_mk hT.left)).2
  have hFmap : ∀ y, F y = stackPointsMap hT.left y :=
    fun y => choose_exists_continuous_points_map_mk_eq hT.left y
  have hFγ : F (show dmFiniteTypeProperStacks.points Rep(T).X from γT) = ξ :=
    (hFmap _).trans ((stackPointsMap_ofScheme_comp _ hT.left _).trans rfl)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Rep(T).X) :=
    dmFiniteTypeProperStacks.pointsTopology Rep(T).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
    dmFiniteTypeProperStacks.pointsTopology G.X
  have hmemF : ∀ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ ((φ.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    let aT : StackFieldPoint Rep(T).X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField,
        ((w.1.W.inclusionOver Rep(T)).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    have haTmem : (Quot.mk _ aT : StackPoints (schemeStack T.left)) ∈
        closure ({γT} : Set (StackPoints (schemeStack T.left))) := by
      rw [hclw]
      refine ⟨show dmFiniteTypeProperStacks.points w.1.W.toStack from Quot.mk _ a, ?_⟩
      exact (hιmap _).trans (stackPointsMap_mk _ a.S a.isSpecOfField a.x)
    have hsub : closure ({γT} : Set (StackPoints (schemeStack T.left))) ⊆
        F ⁻¹' closure ({ξ} : Set (dmFiniteTypeProperStacks.points G.X)) := by
      have h0 : closure ({γT} : Set (StackPoints (schemeStack T.left))) ⊆
          F ⁻¹' closure ({F (show dmFiniteTypeProperStacks.points Rep(T).X from γT)} :
            Set (dmFiniteTypeProperStacks.points G.X)) :=
        closure_minimal (Set.singleton_subset_iff.mpr (subset_closure rfl))
          (isClosed_closure.preimage hFcont)
      rwa [hFγ] at h0
    have himg : F (show dmFiniteTypeProperStacks.points Rep(T).X from Quot.mk _ aT) ∈
        closure ({ξ} : Set (dmFiniteTypeProperStacks.points G.X)) :=
      hsub haTmem
    rw [hcl] at himg
    obtain ⟨b, hb⟩ := himg
    obtain ⟨y, hy⟩ := Quot.exists_rep b
    have hVspec : V.W.pointsMap (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ y) =
        (show dmFiniteTypeProperStacks.points G.X from
          Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩) :=
      (hκmap _).trans (stackPointsMap_mk _ y.S y.isSpecOfField y.x)
    have hab : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
          dmFiniteTypeProperStacks.points G.X) =
        Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ :=
      (show (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            dmFiniteTypeProperStacks.points G.X) =
          Quot.mk _ ⟨aT.S, aT.isSpecOfField,
            (hT.left.app ⟨op aT.S⟩).toFunctor.obj aT.x⟩ from rfl).trans
        ((hFspec aT).symm.trans (hb.symm.trans (by rw [← hy]; exact hVspec)))
    exact ClosedSubstack.mem_of_points_eq V.W
      ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      ⟨y.S, y.isSpecOfField, y.x.obj⟩ hab y.x.property
  have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints w.1 φ V.W hmemF
  let r := w.1.W.liftOver V.W hT hmem
  have hfac := V.W.lift_comp_inclusion φ hmem
  have hcomm : Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from r.left) ≫
      (show V.W.toStack.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
        (V.W.inclusionOver G).left)) ≅
    (show w.1.W.toStack.toSchPseudofunctor ⟶ Rep(T).X.toSchPseudofunctor from
      (w.1.W.inclusionOver Rep(T)).left) ≫
      (show Rep(T).X.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from hT.left)) :=
    ⟨eqToIso hfac⟩
  have hrproper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties Rep(T) w.1)
      (closedSubstack_inherits_stack_properties G V) r :=
    isProperMorphismDMStacks_of_closedSubstacks (schemeStackOver_dm_ft T) hG hT hpT
      w.1.W V.W (closedSubstack_inherits_stack_properties Rep(T) w.1)
      (closedSubstack_inherits_stack_properties G V) r hcomm
  have hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    obtain ⟨γw, hγw⟩ : γT ∈ Set.range w.1.W.pointsMap := hclw ▸ subset_closure rfl
    obtain ⟨aw, haw⟩ := Quot.exists_rep γw
    let aTw : StackFieldPoint Rep(T).X.toSchPseudofunctor :=
      ⟨aw.S, aw.isSpecOfField,
        ((w.1.W.inclusionOver Rep(T)).left.app ⟨op aw.S⟩).toFunctor.obj aw.x⟩
    have hclass : (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨aw.S, aw.isSpecOfField,
            (r.left.app ⟨op aw.S⟩).toFunctor.obj aw.x⟩) = η := by
      apply V.W.pointsMap_embedding.injective
      have ecanon := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (eqToIso hfac) ⟨op aw.S⟩)).app aw.x
      have hfac_app : ((V.W.inclusionOver G).left.app ⟨op aw.S⟩).toFunctor.obj
            ((r.left.app ⟨op aw.S⟩).toFunctor.obj aw.x) ≅
          (φ.app ⟨op aw.S⟩).toFunctor.obj aw.x :=
        ecanon.trans (Iso.refl _)
      have hfull :
          (G.X.toSchPseudofunctor.map (𝟙 aw.S).op.toLoc).toFunctor.obj
            ((r.left.app ⟨op aw.S⟩).toFunctor.obj aw.x).obj ≅
            (G.X.toSchPseudofunctor.map (𝟙 aw.S).op.toLoc).toFunctor.obj
              ((φ.app ⟨op aw.S⟩).toFunctor.obj aw.x) :=
        (Cat.Hom.toNatIso (G.X.toSchPseudofunctor.mapId ⟨op aw.S⟩)).app _ ≪≫
          hfac_app ≪≫ ((Cat.Hom.toNatIso (G.X.toSchPseudofunctor.mapId ⟨op aw.S⟩)).app _).symm
      have hcls : (Quot.mk _ ⟨aw.S, aw.isSpecOfField,
            ((V.W.inclusionOver G).left.app ⟨op aw.S⟩).toFunctor.obj
              ((r.left.app ⟨op aw.S⟩).toFunctor.obj aw.x)⟩ :
            dmFiniteTypeProperStacks.points G.X) =
          Quot.mk _ ⟨aw.S, aw.isSpecOfField, (φ.app ⟨op aw.S⟩).toFunctor.obj aw.x⟩ :=
        Quot.sound ⟨aw.S, aw.isSpecOfField, 𝟙 _, 𝟙 _, ⟨hfull⟩⟩
      have hγeq : (show dmFiniteTypeProperStacks.points Rep(T).X from Quot.mk _ aTw) = γT :=
        ((stackPointsMap_mk _ aw.S aw.isSpecOfField aw.x).symm.trans (hιmap _).symm).trans
          (by rw [haw, hγw])
      exact ((hκmap _).trans
        (stackPointsMap_mk (V.W.inclusionOver G).left aw.S aw.isSpecOfField
          ((r.left.app ⟨op aw.S⟩).toFunctor.obj aw.x))).trans
        (hcls.trans ((hFspec aTw).symm.trans
          ((congrArg F hγeq).trans (hFγ.trans hξeq))))
    have hηmem : η ∈ {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      ⟨aw, hclass.symm⟩
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have hScl : closure ({η} : Set (dmFiniteTypeProperStacks.points V.W.toStack)) ⊆
        closure {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      closure_mono (Set.singleton_subset_iff.mpr hηmem)
    rw [hηcl] at hScl
    exact dense_iff_closure_eq.mpr ((hScl.antisymm (Set.subset_univ _)).symm)
  exact ⟨r, hrproper, hcomm, hdense⟩

end HodgeAtoms.Stack
