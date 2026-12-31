module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_maximal_substacks_finite.points_noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.partition_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import StacksFrontier.Topology.Noetherian.LocallyConnected

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open scoped Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u

/-- A finite-type stack over the spectrum of a field has finitely many connected components. -/
theorem finite_connectedComponents_of_finiteTypeStack {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    Finite (ConnectedComponents (StackPoints X.X)) := by
  haveI : TopologicalSpace.NoetherianSpace (StackPoints X.X) := by
    rw [← dmFiniteTypeProperStacks_pointsTopology X.X]
    exact closedSubstack_points_noetherian (X := X) hX
  exact TauCeti.finite_connectedComponents_of_noetherianSpace

/-- Each connected component of a finite-component stack is cut out by a closed substack whose
inclusion is an open-and-closed component inclusion. -/
theorem exists_isStackConnectedComponentInclusion
    (X : StackInGroupoids.{u}) (c : ConnectedComponents (StackPoints X))
    [Finite (ConnectedComponents (StackPoints X))] :
    ∃ Z : ClosedSubstack X,
      letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
      IsStackConnectedComponentInclusion (F := Z.toStack) (X := X) Z.objects.ι c := by
  classical
  have stackPoints_ofObj_eq_mk : ∀ {X : StackInGroupoids.{u}} {S : Scheme.{u}}
      (hS : IsSpecOfField S)
      (x : X.toSchPseudofunctor.obj (.mk (op S))) (s : S),
      StackPoints.ofObj x s = StackPoints.mk ⟨S, hS, x⟩ := by
    intro X S hS x s
    rw [StackPoints.ofObj_eq_quot_mk]
    let L : Scheme.{u} := Spec (S.residueField s)
    let hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let i : L ⟶ S := S.fromSpecResidueField s
    let y : X.toSchPseudofunctor.obj (.mk (op L)) :=
      (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
    change (Quot.mk _ ⟨L, hL, y⟩ : StackPoints X) =
      Quot.mk _ ⟨S, hS, x⟩
    refine Quot.sound ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
    exact (CategoryTheory.Cat.Hom.toNatIso
      (X.toSchPseudofunctor.mapId (.mk (op L)))).app y
  have ofScheme_pointTrans_eq_ofObj : ∀ {X : StackInGroupoids.{u}}
      {T : Scheme.{u}}
      (z : X.toSchPseudofunctor.obj (.mk (op T))) (s : T),
      StackPoints.ofScheme (pointTrans X.toSchPseudofunctor T z) s =
        StackPoints.ofObj z s := by
    intro X T z s
    rw [StackPoints.ofScheme_eq_ofObj]
    have h := stackPoints_ofObj_pointTrans z
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from
        ULift.up (Discrete.mk (𝟙 T))) s
    simpa using h
  have stackPoints_ofObj_iso' : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {z z' : X.toSchPseudofunctor.obj (.mk (op T))} (e : z ≅ z') (t : T),
      StackPoints.ofObj z t = StackPoints.ofObj z' t := by
    intro X T z z' e t
    obtain ⟨hmod⟩ := exists_pointTrans_modification X.toSchPseudofunctor T e.hom
    have hscheme := StackPoints.ofScheme_eq_of_modification hmod t
    exact (ofScheme_pointTrans_eq_ofObj z t).symm.trans
      (hscheme.trans (ofScheme_pointTrans_eq_ofObj z' t))
  have isClopen_component_fiber : ∀ {X : StackInGroupoids.{u}}
      [Finite (ConnectedComponents (StackPoints X))]
      (c : ConnectedComponents (StackPoints X)),
      IsClopen {y : StackPoints X | ConnectedComponents.mk y = c} := by
    intro X _ c
    obtain ⟨x0, rfl⟩ := ConnectedComponents.surjective_coe c
    have hset : {y : StackPoints X | ConnectedComponents.mk y = ConnectedComponents.mk x0} =
        connectedComponent x0 := by
      ext y
      rw [Set.mem_setOf_eq, ConnectedComponents.coe_eq_coe']
    rw [hset]
    exact Stacks.TopologicalSpace.isClopen_connectedComponent_of_finite_connectedComponents x0
  have continuous_stackPoints_ofScheme : ∀ {U : Scheme.{u}} {X : StackInGroupoids.{u}}
      (p : StackInGroupoids.Hom (schemeStack U) X),
      @Continuous U (StackPoints X) inferInstance (StackPoints.instTopologicalSpace X)
        (StackPoints.ofScheme p) := by
    intro U X p
    have h1 : @Continuous U (StackPoints X) inferInstance
        (TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance)
        (StackPoints.ofScheme p) := continuous_coinduced_rng
    have h2 : @Continuous U (StackPoints X) inferInstance
        (⨆ (q : StackInGroupoids.Hom (schemeStack U) X),
          TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance)
        (StackPoints.ofScheme p) :=
      continuous_iSup_rng (i := p) h1
    exact continuous_iSup_rng (i := U) h2
  have continuous_stackPoints_ofObj : ∀ {T : Scheme.{u}} {X : StackInGroupoids.{u}}
      (x : X.toSchPseudofunctor.obj (.mk (op T))),
      @Continuous T (StackPoints X) inferInstance (StackPoints.instTopologicalSpace X)
        (fun t => StackPoints.ofObj x t) := by
    intro T X x
    let p : StackInGroupoids.Hom (schemeStack T) X := pointTrans X.toSchPseudofunctor T x
    have hfun : (fun t : T => StackPoints.ofObj x t) = StackPoints.ofScheme p := by
      funext t
      rw [StackPoints.ofScheme_eq_ofObj]
      symm
      simpa using stackPoints_ofObj_pointTrans x
        (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from
          ULift.up (Discrete.mk (𝟙 T))) t
    rw [hfun]
    exact continuous_stackPoints_ofScheme p
  let P : X.toSchPseudofunctor.ObjectProperty :=
    { prop := fun T x => ∀ t : T.as.unop,
        ConnectedComponents.mk (StackPoints.ofObj x t) = c }
  haveI : P.IsClosedUnderIsomorphisms :=
    { isClosedUnderIsomorphisms := fun T => ⟨by
        intro x y e hx t
        rw [← stackPoints_ofObj_iso' e t]
        exact hx t⟩ }
  haveI : P.IsClosedUnderMapObj :=
    { map_obj := fun {T S x} hx g => by
        intro t
        change ConnectedComponents.mk
          (StackPoints.ofObj ((X.toSchPseudofunctor.map g).toFunctor.obj x) t) = c
        rw [show (X.toSchPseudofunctor.map g).toFunctor.obj x =
          (X.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.obj x from rfl]
        rw [ofObj_map g.as.unop x t]
        exact hx (g.as.unop t) }
  have hW : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
      IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
        P.prop ⟨op V⟩ ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W := by
    intro T x
    let S : Set T := {t : T | ConnectedComponents.mk (StackPoints.ofObj x t) = c}
    have hclopen : IsClopen S :=
      (isClopen_component_fiber (X := X) c).preimage (continuous_stackPoints_ofObj x)
    refine ⟨⟨S, hclopen.isOpen⟩, hclopen.isClosed, fun V g => ?_⟩
    change (∀ v : V, ConnectedComponents.mk
        (StackPoints.ofObj ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) v) = c) ↔
      ∀ v : V, ConnectedComponents.mk (StackPoints.ofObj x (g v)) = c
    refine forall_congr' fun v => ?_
    rw [ofObj_map g x v]
  obtain ⟨hs, hclosed, hopen⟩ := exists_isStack_isClosedImmersion_of_clopen_loci P hW
  let Z : ClosedSubstack X :=
    { objects := P
      isClosedUnderIsomorphisms := inferInstance
      isClosedUnderMapObj := inferInstance
      isStack := hs
      isClosedImmersion := hclosed }
  letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  refine ⟨Z, ?_⟩
  refine isStackConnectedComponentInclusion_mk (F := Z.toStack) (X := X)
    (i := Z.objects.ι) (c := c) hopen hclosed ?_
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep z
    rcases a with ⟨S, hS, x⟩
    have hpt : stackPointsMap (X := Z.toStack) (Y := X) Z.objects.ι
        (StackPoints.mk ⟨S, hS, x⟩) =
        StackPoints.mk ⟨S, hS, x.obj⟩ := by
      change stackPointsMap (X := Z.toStack) (Y := X) Z.objects.ι
        (Quot.mk _ ⟨S, hS, x⟩) = Quot.mk _ ⟨S, hS, x.obj⟩
      rw [stackPointsMap_mk (X := Z.toStack) (Y := X) Z.objects.ι S hS x]
      rfl
    rw [hpt]
    change ConnectedComponents.mk (StackPoints.mk ⟨S, hS, x.obj⟩ : StackPoints X) = c
    obtain ⟨s0⟩ := nonempty_of_isSpecOfField hS
    rw [← stackPoints_ofObj_eq_mk hS x.obj s0]
    exact x.property s0
  · intro hy
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep y
    rcases a with ⟨S, hS, x⟩
    have hprop : P.prop ⟨op S⟩ x := fun s => by
      have h := congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_mk hS x s)
      exact h.trans hy
    refine ⟨StackPoints.mk (X := Z.toStack)
      ⟨S, hS, { obj := x, property := hprop }⟩, ?_⟩
    have hpt : stackPointsMap (X := Z.toStack) (Y := X) Z.objects.ι
        (StackPoints.mk (X := Z.toStack)
          ⟨S, hS, { obj := x, property := hprop }⟩) =
        StackPoints.mk ⟨S, hS, x⟩ := by
      change stackPointsMap (X := Z.toStack) (Y := X) Z.objects.ι
        (Quot.mk _ ⟨S, hS, { obj := x, property := hprop }⟩) =
        Quot.mk _ ⟨S, hS, x⟩
      rw [stackPointsMap_mk (X := Z.toStack) (Y := X) Z.objects.ι S hS
        { obj := x, property := hprop }]
      rfl
    exact hpt

/-- Two linear maps on the rational Chow group of a separated finite-type stack with finitely
many connected components agree when they agree after proper pushforward from every connected
component. -/
theorem chow_eq_of_connectedComponent_pushforwards
    {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    [Fintype (ConnectedComponents (StackPoints X.X))]
    (a : ℤ) {N : Type*} [AddCommGroup N] [Module ℚ N]
    (f g : rationalChowGroup X.X a →ₗ[ℚ] N)
    (h : ∀ (c : ConnectedComponents (StackPoints X.X))
      (M' : StackOver (Spec (CommRingCat.of K))) (i : StackOver.Hom M' X)
      (hinc : IsStackConnectedComponentInclusion i.left c)
      (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M')
      (hp : IsProperMorphismDMStacks hM' hX i)
      (z : rationalChowGroup M'.X a),
      f (chowProperPushforward K a hM' hX i hp z) =
        g (chowProperPushforward K a hM' hX i hp z)) :
    f = g := by
  classical
  have points_map_continuous_choose_eq_stackPointsMap :
      ∀ {A B : StackInGroupoids.{0}} (φ : StackInGroupoids.Hom A B)
        (z : StackPoints A),
      Classical.choose (points_map_continuous φ) z = stackPointsMap φ z := by
    intro A B φ z
    induction z using Quot.ind with
    | mk a =>
      rcases a with ⟨S, hS, x⟩
      exact (pointsMap_mk φ S hS x).trans (stackPointsMap_mk φ S hS x).symm
  let piece : ConnectedComponents (StackPoints X.X) → ClosedSubstack X.X :=
    fun c => (exists_isStackConnectedComponentInclusion X.X c).choose
  have hinc : ∀ c, IsStackConnectedComponentInclusion
      ((piece c).inclusionOver X).left c :=
    fun c => (exists_isStackConnectedComponentInclusion X.X c).choose_spec
  have hopenOf : ∀ c, representableOpenImmersion X.X.toSchPseudofunctor
      ((piece c).toStackOver X).X.toSchPseudofunctor
      ((piece c).inclusionOver X).left := by
    intro c
    exact isStackConnectedComponentInclusion_open (hinc c)
  let n := Fintype.card (ConnectedComponents (StackPoints X.X))
  let eqv : ConnectedComponents (StackPoints X.X) ≃ Fin n :=
    Fintype.equivFin _
  let pieceF : Fin n → ClosedSubstack X.X := fun i => piece (eqv.symm i)
  have hincF : ∀ i : Fin n, IsStackConnectedComponentInclusion
      ((pieceF i).inclusionOver X).left (eqv.symm i) :=
    fun i => hinc (eqv.symm i)
  have hopenF : ∀ i : Fin n, representableOpenImmersion X.X.toSchPseudofunctor
      ((pieceF i).toStackOver X).X.toSchPseudofunctor
      ((pieceF i).inclusionOver X).left :=
    fun i => hopenOf (eqv.symm i)
  let part : ConePresentationPartition X (Fin n) :=
    { piece := pieceF
      isOpen := hopenF
      disjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        obtain ⟨yi, hyi⟩ := Set.mem_range.mp hxi
        obtain ⟨yj, hyj⟩ := Set.mem_range.mp hxj
        have h1 : stackPointsMap ((pieceF i).inclusionOver X).left yi = x :=
          (points_map_continuous_choose_eq_stackPointsMap _ yi).symm.trans hyi
        have h2 : stackPointsMap ((pieceF j).inclusionOver X).left yj = x :=
          (points_map_continuous_choose_eq_stackPointsMap _ yj).symm.trans hyj
        have hmi : ConnectedComponents.mk x = eqv.symm i := by
          have hx : x ∈ Set.range (stackPointsMap ((pieceF i).inclusionOver X).left) :=
            ⟨yi, h1⟩
          have hrange := isStackConnectedComponentInclusion_range_eq (hincF i)
          rw [hrange] at hx
          exact hx
        have hmj : ConnectedComponents.mk x = eqv.symm j := by
          have hx : x ∈ Set.range (stackPointsMap ((pieceF j).inclusionOver X).left) :=
            ⟨yj, h2⟩
          have hrange := isStackConnectedComponentInclusion_range_eq (hincF j)
          rw [hrange] at hx
          exact hx
        exact hij (eqv.symm.injective (hmi.symm.trans hmj))
      covers := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
        let c : ConnectedComponents (StackPoints X.X) := ConnectedComponents.mk x
        let i : Fin n := eqv c
        have hpiece : pieceF i = piece c := by
          simp only [pieceF, i, Equiv.symm_apply_apply]
        have hx : x ∈ Set.range (stackPointsMap ((pieceF i).inclusionOver X).left) := by
          rw [hpiece, isStackConnectedComponentInclusion_range_eq (hinc c)]
          change ConnectedComponents.mk x = c
          rfl
        obtain ⟨y, hy⟩ := hx
        refine ⟨i, y, ?_⟩
        exact (points_map_continuous_choose_eq_stackPointsMap _ y).trans hy }
  have hPiece : ∀ i : Fin n, IsSeparatedDMFiniteType ((part.piece i).toStackOver X) :=
    fun i => isSeparatedDMFiniteType_closedSubstack X hX (part.piece i)
  have hProper : ∀ i : Fin n, IsProperMorphismDMStacks (hPiece i) hX
      ((part.piece i).inclusionOver X) :=
    fun i => closedSubstack_inclusionOver_isProper hX (part.piece i) (hPiece i)
  refine LinearMap.ext fun α => ?_
  obtain ⟨β, hβ⟩ := exists_chow_eq_sum_pushforward (X := X) hX part hPiece hProper a α
  calc
    f α = f (∑ i : Fin n, chowProperPushforward K a (hPiece i) hX
        ((part.piece i).inclusionOver X) (hProper i) (β i)) := by rw [hβ]
    _ = ∑ i : Fin n, f (chowProperPushforward K a (hPiece i) hX
        ((part.piece i).inclusionOver X) (hProper i) (β i)) := by rw [map_sum]
    _ = ∑ i : Fin n, g (chowProperPushforward K a (hPiece i) hX
        ((part.piece i).inclusionOver X) (hProper i) (β i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact h (eqv.symm i) ((part.piece i).toStackOver X) ((part.piece i).inclusionOver X)
        (by simpa only [part, pieceF] using hinc (eqv.symm i))
        (hPiece i) (hProper i) (β i)
    _ = g (∑ i : Fin n, chowProperPushforward K a (hPiece i) hX
        ((part.piece i).inclusionOver X) (hProper i) (β i)) := by rw [map_sum]
    _ = g α := by rw [← hβ]

end HodgeAtoms.Stack
