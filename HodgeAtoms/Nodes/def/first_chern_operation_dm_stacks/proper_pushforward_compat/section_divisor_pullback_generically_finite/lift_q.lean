module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_atlas_generic.birational_generic_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_lifts_proper_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.NoetherianSpace

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Lifting a proper dense-image morphism of integral closed substacks through supplied
normalizations: if `factor : W ⟶ V` is proper with dense image on stack points, then for any
normalization data `aW` of `W` and `aV` of `V` there is a proper morphism
`q : aW.source ⟶ aV.source` with `aW.nu ≫ factor ≅ q ≫ aV.nu`. -/
@[blueprint "section_divisor_pullback_generically_finite.lift_q"]
theorem sectionDivisor_pullback_generically_finite_lift_q
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (m : ℤ)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hfactor : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) factor)
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V) :
    ∃ q : StackOver.Hom aW.source aV.source,
      IsProperMorphismDMStacks
        ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
          aW.sourceWhole.isFiniteType⟩
        ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
          aV.sourceWhole.isFiniteType⟩ q ∧
      Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
            W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
            (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              factor.left)) ≅
          ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
              q.left) ≫
            (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              aV.nu.left))) := by
  classical
  obtain ⟨U, pat, hUaff, hlft, hEt, hSurj⟩ :=
    exists_affine_etale_atlas aW.source aW.sourceWhole.isDeligneMumford
      aW.sourceWhole.isFiniteType
  have hcontMap : ∀ {A B : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A B),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap φ) := by
    intro A B φ
    obtain ⟨f, hfcont, hfform⟩ := stackPoints_map_continuous φ
    have hf_eq : f = stackPointsMap φ := by
      funext x
      obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
      exact (hfform a).trans (stackPointsMap_mk φ a.S a.isSpecOfField a.x).symm
    exact hf_eq ▸ hfcont
  -- Generic points of the atlas map to the generic point of `V` under `aW.nu ≫ factor`.
  have hgen : ∀ η : genericPoints U.left,
      StackPoints.ofScheme (pat.left ≫ aW.nu.left ≫ factor.left) η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := V.W.toStack)
          aV.birationalOpenMap.left)) := by
    intro η
    have hgenSrc : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
        (StackPoints.ofScheme pat.left η.val) Set.univ := by
      classical
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology aW.source.X
      have hSm : IsRepresentableWith (HoldsViaSome @Smooth) pat.left := by
        refine ⟨hEt.1, hEt.2.1, fun T t => ?_⟩
        obtain ⟨R, π, hπ⟩ := hEt.2.2 T t
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩
      let Aatlas : SmoothAtlas aW.source.X.toSchPseudofunctor := ⟨U.left, pat.left, hSm, hSurj⟩
      have hcont : Continuous (fun s : U.left =>
          dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left s) :=
        smoothAtlas_pointOfScheme_continuous aW.source.X Aatlas
      have hopen : IsOpenMap (fun s : U.left =>
          dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left s) :=
        smoothAtlas_pointOfScheme_isOpenMap aW.source.X Aatlas
      have hφeq : (fun s : U.left => StackPoints.ofScheme pat.left s) =
          (fun s : U.left =>
            dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left s) :=
        funext fun s => (dmFiniteTypeProperStacks_pointOfScheme pat.left s).symm
      have hirrSrc : IrreducibleSpace (dmFiniteTypeProperStacks.points aW.source.X) := by
        letI : TopologicalSpace
            (dmFiniteTypeProperStacks.points aW.sourceWhole.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology aW.sourceWhole.W.toStack
        haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points aW.sourceWhole.W.toStack) :=
          aW.sourceWhole.irreducible
        obtain ⟨ι, hιemb, hιmk⟩ := aW.sourceWhole.W.exists_isClosedEmbedding_points
        have hιsurj : Function.Surjective ι := by
          rintro y
          obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep y
          have hprop : aW.sourceWhole.W.objects.prop ⟨op S⟩ x := by
            rw [aW.source_is_whole]
            trivial
          refine ⟨Quot.mk _ ⟨S, hS, ⟨x, hprop⟩⟩, ?_⟩
          exact hιmk ⟨S, hS, ⟨x, hprop⟩⟩
        exact Function.Surjective.irreducibleSpace hιemb.continuous hιsurj
      haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points aW.source.X) := hirrSrc
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.toOver.left) :=
        dmFiniteTypeProperStacks.pointsTopology aW.source.toOver.left
      haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points aW.source.toOver.left) := hirrSrc
      letI : TopologicalSpace (StackPoints aW.source.toOver.left) :=
        dmFiniteTypeProperStacks.pointsTopology aW.source.toOver.left
      haveI : IrreducibleSpace (StackPoints aW.source.toOver.left) := hirrSrc
      haveI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
      haveI : CompactSpace U.left := by
        haveI := hUaff
        infer_instance
      haveI : IsNoetherian U.left :=
        (AlgebraicGeometry.isNoetherian_iff U.left).mpr ⟨inferInstance, inferInstance⟩
      have hηcomp : closure {η.val} ∈ irreducibleComponents U.left := η.2
      obtain ⟨o, ho_open, ho_ne, ho_sub⟩ :=
        TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
          _ hηcomp
      have hsub : (fun s : U.left => StackPoints.ofScheme pat.left s) '' o ⊆
          closure {StackPoints.ofScheme pat.left η.val} := by
        rw [hφeq]
        have hstep1 : (fun s : U.left =>
              dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left s) '' o ⊆
            (fun s : U.left =>
              dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left s) ''
              closure {η.val} := by
          rintro y ⟨x, hx, rfl⟩
          exact ⟨x, ho_sub hx, rfl⟩
        have hstep2 : (fun s : U.left =>
              dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left s) ''
              closure {η.val} ⊆
            closure {StackPoints.ofScheme pat.left η.val} := by
          have h2 := image_closure_subset_closure_image hcont (s := {η.val})
          refine h2.trans ?_
          rw [Set.image_singleton]
          have hpt : dmFiniteTypeProperStacks.pointOfScheme aW.source.X U.left pat.left η.val =
              StackPoints.ofScheme pat.left η.val :=
            dmFiniteTypeProperStacks_pointOfScheme pat.left η.val
          rw [hpt]
          exact fun _ hx => hx
        exact hstep1.trans hstep2
      have hφo_open : IsOpen ((fun s : U.left => StackPoints.ofScheme pat.left s) '' o) := by
        rw [hφeq]
        exact hopen o ho_open
      have hφo_ne : ((fun s : U.left => StackPoints.ofScheme pat.left s) '' o).Nonempty :=
        ho_ne.image _
      show closure {StackPoints.ofScheme pat.left η.val} = Set.univ
      have hdenseo : Dense ((fun s : U.left => StackPoints.ofScheme pat.left s) '' o) :=
        hφo_open.dense hφo_ne
      apply Set.eq_univ_of_forall
      intro y
      have hmem := closure_mono hsub (hdenseo y)
      rwa [closure_closure] at hmem
    have hdenseNu : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (Set.range (stackPointsMap aW.nu.left)) := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      have hψeq : Classical.choose (points_map_continuous (Y := W.W.toStack)
            aW.birationalOpenMap.left)
          = stackPointsMap aW.birationalOpenMap.left := by
        apply points_map_unique
        · intro T t s
          exact (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
            aW.birationalOpenMap.left)).2 T t s
        · intro T t s
          exact (congrArg (stackPointsMap aW.birationalOpenMap.left)
              (dmFiniteTypeProperStacks_pointOfScheme t s)).trans
            ((stackPointsMap_ofScheme_comp t aW.birationalOpenMap.left s).trans
              (dmFiniteTypeProperStacks_pointOfScheme
                (t.vcomp aW.birationalOpenMap.left) s).symm)
      have hdenseJ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
          (Set.range (stackPointsMap aW.birationalOpenMap.left)) :=
        hψeq ▸ aW.birationalDense
      have hsub : Set.range (stackPointsMap aW.birationalOpenMap.left)
          ⊆ Set.range (stackPointsMap aW.nu.left) := by
        rintro y ⟨v, rfl⟩
        obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep v
        have hequiv : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aW.nu.left
              aW.birationalOpenMap.left).app (.mk (op S))).toFunctor.IsEquivalence :=
          (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
            aW.birationalProjectionEquivalence S
        haveI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aW.nu.left
              aW.birationalOpenMap.left).app (.mk (op S))).toFunctor.IsEquivalence := hequiv
        let w := (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aW.nu.left
              aW.birationalOpenMap.left).app (.mk (op S))).toFunctor.asEquivalence).inverse.obj x
        let e := (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aW.nu.left
              aW.birationalOpenMap.left).app (.mk (op S))).toFunctor.asEquivalence).counitIso.app x
        refine ⟨Quot.mk _ ⟨S, hS, w.fst⟩, ?_⟩
        have hsound : (show dmFiniteTypeProperStacks.points W.W.toStack from
              Quot.mk _ ⟨S, hS, (aW.nu.left.app (.mk (op S))).toFunctor.obj w.fst⟩) =
            (show dmFiniteTypeProperStacks.points W.W.toStack from
              Quot.mk _ ⟨S, hS,
                (aW.birationalOpenMap.left.app (.mk (op S))).toFunctor.obj x⟩) := by
          refine Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
                (.mk (op S)))).app ((aW.nu.left.app (.mk (op S))).toFunctor.obj w.fst) ≪≫
              (w.iso ≪≫ (aW.birationalOpenMap.left.app (.mk (op S))).toFunctor.mapIso e) ≪≫
              (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
                (.mk (op S)))).symm.app
                ((aW.birationalOpenMap.left.app (.mk (op S))).toFunctor.obj x)
        exact (stackPointsMap_mk aW.nu.left S hS w.fst).trans
          (hsound.trans (stackPointsMap_mk aW.birationalOpenMap.left S hS x).symm)
      exact hdenseJ.mono hsub
    have hdenseFZ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (Set.range (stackPointsMap factor.left)) := by
      have hset : Set.range (stackPointsMap factor.left) =
          {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField,
                (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep x
          exact ⟨⟨S, hS, x⟩, stackPointsMap_mk factor.left S hS x⟩
        · rintro ⟨a, rfl⟩
          exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩,
            stackPointsMap_mk factor.left a.S a.isSpecOfField a.x⟩
      have hd := hdense
      rw [← hset] at hd
      exact hd
    have hpt : StackPoints.ofScheme (pat.left ≫ aW.nu.left ≫ factor.left) η.val =
        stackPointsMap factor.left
          (stackPointsMap aW.nu.left (StackPoints.ofScheme pat.left η.val)) :=
      (stackPointsMap_ofScheme_comp (pat.left.vcomp aW.nu.left) factor.left η.val).symm.trans
        (congrArg (stackPointsMap factor.left)
          (stackPointsMap_ofScheme_comp pat.left aW.nu.left η.val).symm)
    rw [hpt]
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aW.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology aW.source.toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (W.W.toStackOver X).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (V.W.toStackOver Y).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver Y).toOver.left
    have hgenW : IsGenericPoint
        (stackPointsMap aW.nu.left (StackPoints.ofScheme pat.left η.val)) Set.univ := by
      have himg := hgenSrc.image (hcontMap aW.nu.left)
      have h2 : closure (stackPointsMap aW.nu.left '' Set.univ) = Set.univ := by
        rw [Set.image_univ]
        exact hdenseNu.closure_eq
      exact himg.trans h2
    have hgenV : IsGenericPoint
        (stackPointsMap factor.left
          (stackPointsMap aW.nu.left (StackPoints.ofScheme pat.left η.val))) Set.univ := by
      have himg := hgenW.image (hcontMap factor.left)
      have h2 : closure (stackPointsMap factor.left '' Set.univ) = Set.univ := by
        rw [Set.image_univ]
        exact hdenseFZ.closure_eq
      exact himg.trans h2
    exact flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic_birational_generic_mem_range
      V aV _ hgenV
  haveI : IsNormalScheme U.left := aW.normal_etale_chart U.left pat.left hEt
  haveI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have hqstr : ∀ (S : Scheme.{u}) (h : S ⟶ U.left),
      (V.W.toStackOver Y).str (((pat.left ≫ aW.nu.left ≫ factor.left).app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U.left)) from ⟨⟨h⟩⟩)) = h ≫ U.hom := by
    intro S h
    change (V.W.toStackOver Y).str
      ((factor.left.app (.mk (op S))).toFunctor.obj
        ((aW.nu.left.app (.mk (op S))).toFunctor.obj
          ((pat.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩))) = h ≫ U.hom
    calc (V.W.toStackOver Y).str
          ((factor.left.app (.mk (op S))).toFunctor.obj
            ((aW.nu.left.app (.mk (op S))).toFunctor.obj
              ((pat.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩)))
        = (W.W.toStackOver X).str
            ((aW.nu.left.app (.mk (op S))).toFunctor.obj
              ((pat.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩)) :=
          StackOver.Hom.str_app factor S _
      _ = aW.source.str ((pat.left.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩) :=
          StackOver.Hom.str_app aW.nu S _
      _ = (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver _).str ⟨⟨h⟩⟩ :=
          StackOver.Hom.str_app pat S _
      _ = h ≫ U.hom := rfl
  obtain ⟨pLeft, hpLeft_base, ⟨eTL⟩⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift_g_scheme_normal aV U.left U.hom
      (pat.left ≫ aW.nu.left ≫ factor.left) hqstr hgen
  let ψLeft : (schemeStack U.left).toSchPseudofunctor ⟶
      (aV.sourceWhole.W.toStackOver aV.source).X.toSchPseudofunctor :=
    aV.sourceWhole.W.lift pLeft (fun _ _ => by rw [aV.source_is_whole]; trivial)
  have hliftcomp : ψLeft.vcomp (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left =
      pLeft :=
    aV.sourceWhole.W.lift_comp_inclusion pLeft _
  have hψstr' : ∀ (T : Scheme.{u})
      (x : (schemeStack U.left).toSchPseudofunctor.obj (.mk (op T))),
      (aV.sourceWhole.W.toStackOver aV.source).str ((ψLeft.app (.mk (op T))).toFunctor.obj x) =
        (schemeOverStack (Over.mk U.hom)).str x := by
    intro T x
    obtain ⟨⟨h⟩⟩ := x
    have hpt : ((ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left.app
          (.mk (op T))).toFunctor.obj ((ψLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩) =
        ((pLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩) :=
      congrArg (fun F => ((F.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)) hliftcomp
    calc (aV.sourceWhole.W.toStackOver aV.source).str
          ((ψLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)
        = aV.source.str (((ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left.app
            (.mk (op T))).toFunctor.obj ((ψLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)) :=
          (StackOver.Hom.str_app (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W) T _).symm
      _ = aV.source.str ((pLeft.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩) :=
          congrArg aV.source.str hpt
      _ = (schemeOverStack (Over.mk U.hom)).str ⟨⟨h⟩⟩ :=
          congrArg (pt (yoneda.obj (Spec (CommRingCat.of K))))
            (congrArg (fun F => ((F.app (.mk (op T))).toFunctor.obj ⟨⟨h⟩⟩)) hpLeft_base)
  let ψSO : StackOver.Hom (schemeOverStack (Over.mk U.hom))
      (aV.sourceWhole.W.toStackOver aV.source) :=
    StackOver.Hom.mk' ψLeft hψstr'
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) pat.left := by
    refine ⟨hEt.1, hEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas aW.source.X.toSchPseudofunctor := ⟨U.left, pat.left, hsmooth, hSurj⟩
  have hatlas : aW.source.atlasStr A = U.hom := by
    show aW.source.str ((pat.left.app (.mk (op U.left))).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩) = U.hom
    rw [StackOver.Hom.str_app pat U.left ⟨⟨𝟙 U.left⟩⟩]
    exact Category.id_comp U.hom
  have hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      (aV.sourceWhole.W.toStackOver aV.source).str
        ((ψSO.left.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) =
        h ≫ aW.source.atlasStr A := by
    intro T h
    rw [hatlas]
    exact hψstr' T ⟨⟨h⟩⟩
  obtain ⟨eZ⟩ := hcomm
  have hliftcomp' : ψLeft ≫ (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left =
      pLeft := hliftcomp
  have hψiso : ((ψSO.left ≫ (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left) ≫
        aV.nu.left : (schemeStack U.left).toSchPseudofunctor ⟶
          (V.W.toStackOver Y).X.toSchPseudofunctor) ≅
      (pat.left ≫ aW.nu.left ≫ factor.left) := by
    show (((ψLeft ≫ (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left) ≫
        aV.nu.left : (schemeStack U.left).toSchPseudofunctor ⟶
          (V.W.toStackOver Y).X.toSchPseudofunctor) ≅ _)
    exact Bicategory.whiskerRightIso (eqToIso hliftcomp') aV.nu.left ≪≫ eTL
  let pf : (schemeStack U.left).toSchPseudofunctor ⟶ aW.source.X.toSchPseudofunctor :=
    pat.left
  let κstep1 : (((ψSO.left ≫ (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left) ≫
        aV.nu.left) ≫ (ClosedSubstack.inclusionOver Y V.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((pat.left ≫ aW.nu.left ≫ factor.left) ≫ (ClosedSubstack.inclusionOver Y V.W).left) :=
    Bicategory.whiskerRightIso hψiso (ClosedSubstack.inclusionOver Y V.W).left
  let κstep2 : ((pf ≫ (aW.nu.left ≫ factor.left)) ≫
        (ClosedSubstack.inclusionOver Y V.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (((pf ≫ aW.nu.left) ≫ factor.left) ≫ (ClosedSubstack.inclusionOver Y V.W).left) :=
    Bicategory.whiskerRightIso (α_ pf aW.nu.left factor.left).symm
      (ClosedSubstack.inclusionOver Y V.W).left
  let κstep3 : (((pf ≫ aW.nu.left) ≫ factor.left) ≫
        (ClosedSubstack.inclusionOver Y V.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((pf ≫ aW.nu.left) ≫ (factor.left ≫ (ClosedSubstack.inclusionOver Y V.W).left)) :=
    α_ (pf ≫ aW.nu.left) factor.left (ClosedSubstack.inclusionOver Y V.W).left
  let κstep4 : ((pf ≫ aW.nu.left) ≫ (factor.left ≫
        (ClosedSubstack.inclusionOver Y V.W).left) :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((pf ≫ aW.nu.left) ≫ ((ClosedSubstack.inclusionOver X W.W).left ≫ p.left)) :=
    Bicategory.whiskerLeftIso (pf ≫ aW.nu.left) eZ
  let κstep5 : ((pf ≫ aW.nu.left) ≫ ((ClosedSubstack.inclusionOver X W.W).left ≫ p.left) :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (pf ≫ aW.nu.left ≫ (ClosedSubstack.inclusionOver X W.W).left ≫ p.left) :=
    (α_ pf aW.nu.left ((ClosedSubstack.inclusionOver X W.W).left ≫ p.left))
  let κ : (((ψSO.left ≫ (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left) ≫
        aV.nu.left) ≫ (ClosedSubstack.inclusionOver Y V.W).left :
        (schemeStack U.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (pat.left ≫ aW.nu.left ≫ (ClosedSubstack.inclusionOver X W.W).left ≫ p.left) :=
    κstep1 ≪≫ κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5
  obtain ⟨θ, hθnat, hθcoc, hθκ⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift_g_theta K V aV W aW p factor ⟨eZ.hom.as⟩ A
     inferInstance inferInstance ψSO.left ⟨hψiso⟩ hgen κ
  have hAlg : IsAlgebraicStack (aV.sourceWhole.W.toStackOver aV.source).X :=
    (closedSubstack_is_delignemumford aV.source aV.sourceWhole).isAlgebraicStack
  obtain ⟨gSO, μ, hμiso, hμθ⟩ :=
    StacksBridge.exists_hom_of_atlasDescent_toStack A hAlg ψSO.left hψstr θ hθnat hθcoc
  let lg : aW.source.X.toSchPseudofunctor ⟶
      (aV.sourceWhole.W.toStackOver aV.source).X.toSchPseudofunctor := gSO.left
  let liν : (aV.sourceWhole.W.toStackOver aV.source).X.toSchPseudofunctor ⟶
      aV.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left
  let lnν : aV.source.X.toSchPseudofunctor ⟶
      (V.W.toStackOver Y).X.toSchPseudofunctor := aV.nu.left
  let liY : (V.W.toStackOver Y).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver Y V.W).left
  let pSO : StackOver.Hom aW.source (V.W.toStackOver Y) := StackOver.Hom.mk' (((lg ≫ liν) ≫ lnν)) (by
    intro T x
    change (V.W.toStackOver Y).str (((lnν.app (.mk (op T))).toFunctor.obj
      ((liν.app (.mk (op T))).toFunctor.obj
        ((lg.app (.mk (op T))).toFunctor.obj x)))) = aW.source.str x
    calc (V.W.toStackOver Y).str (((lnν.app (.mk (op T))).toFunctor.obj
            ((liν.app (.mk (op T))).toFunctor.obj
              ((lg.app (.mk (op T))).toFunctor.obj x))))
        = aV.source.str ((liν.app (.mk (op T))).toFunctor.obj
            ((lg.app (.mk (op T))).toFunctor.obj x)) :=
          StackOver.Hom.str_app aV.nu T _
      _ = (aV.sourceWhole.W.toStackOver aV.source).str
            ((lg.app (.mk (op T))).toFunctor.obj x) :=
          StackOver.Hom.str_app (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W) T _
      _ = aW.source.str x := StackOver.Hom.str_app gSO T _)
  let qSO : aW.source.toOver ⟶ (V.W.toStackOver Y).toOver :=
    aW.nu ≫ factor
  let ψ' : (schemeStack A.U).toSchPseudofunctor ⟶ (V.W.toStackOver Y).X.toSchPseudofunctor :=
    (ψSO.left ≫ liν) ≫ lnν
  let θV : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ'.app (.mk (op T))).toFunctor.obj a ≅
        (ψ'.app (.mk (op T))).toFunctor.obj b) := by
    intro T a b e
    exact ((liν ≫ lnν).app (.mk (op T))).toFunctor.mapIso (θ e)
  let aM : (schemeStack A.U).toSchPseudofunctor ⟶ aW.source.X.toSchPseudofunctor := A.map
  let assocIsoV : (aM ≫ ((lg ≫ liν) ≫ lnν)) ≅ (((aM.vcomp lg) ≫ liν) ≫ lnν) :=
    (α_ aM (lg ≫ liν) lnν).symm ≪≫
    (Bicategory.whiskerRightIso (α_ aM lg liν) lnν).symm
  let ηp : Pseudofunctor.StrongTrans.Modification (A.map.vcomp pSO.left) ψ' :=
    (assocIsoV.hom ≫ Pseudofunctor.StrongTrans.whiskerRight
      (Pseudofunctor.StrongTrans.whiskerRight
        (Pseudofunctor.StrongTrans.Hom.of μ) liν) lnν).as
  let ηq : Pseudofunctor.StrongTrans.Modification (A.map.vcomp qSO.left) ψ' :=
    hψiso.inv.as
  have hηpiso : ∀ (T : Scheme.{u})
      (x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηp.app (.mk (op T))).toNatTrans.app x) := by
    intro T x
    haveI := hμiso T x
    haveI : IsIso ((assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app x) :=
      ⟨(assocIsoV.inv.as.app (.mk (op T))).toNatTrans.app x,
        congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) assocIsoV.hom_inv_id,
        congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) assocIsoV.inv_hom_id⟩
    change IsIso ((assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app x ≫
      (((lnν.app (.mk (op T))).toFunctor.map
        ((liν.app (.mk (op T))).toFunctor.map
          ((μ.app (.mk (op T))).toNatTrans.app x)))))
    infer_instance
  have hηqiso : ∀ (T : Scheme.{u})
      (x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηq.app (.mk (op T))).toNatTrans.app x) := by
    intro T x
    exact ⟨(hψiso.hom.as.app (.mk (op T))).toNatTrans.app x,
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) hψiso.inv_hom_id,
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x) hψiso.hom_inv_id⟩
  have hηpθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((pSO.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
          (ηp.app (.mk (op T))).toNatTrans.app b =
        (ηp.app (.mk (op T))).toNatTrans.app a ≫ (θV e).hom := by
    intro T a b e
    have hμ' := congrArg (((liν ≫ lnν).app (.mk (op T))).toFunctor.map) (hμθ e)
    have hμ2 : (((liν ≫ lnν).app (.mk (op T))).toFunctor.map
          ((lg.app (.mk (op T))).toFunctor.mapIso e).hom) ≫
        (((liν ≫ lnν).app (.mk (op T))).toFunctor.map
          ((μ.app (.mk (op T))).toNatTrans.app b)) =
      (((liν ≫ lnν).app (.mk (op T))).toFunctor.map
          ((μ.app (.mk (op T))).toNatTrans.app a)) ≫
        (((liν ≫ lnν).app (.mk (op T))).toFunctor.map (θ e).hom) :=
      (Functor.map_comp _ _ _).symm.trans (hμ'.trans (Functor.map_comp _ _ _))
    have hcomp : ∀ x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)),
        (assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app x = 𝟙 _ := by
      intro x
      simp [assocIsoV]
      exact (CategoryTheory.Cat.Hom₂.comp_app (𝟙 _) (𝟙 _) x).trans (by simp)
    have hassoc : ((((lg ≫ liν) ≫ lnν).app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app b =
      (assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app a ≫
        (((liν ≫ lnν).app (.mk (op T))).toFunctor.map
          ((lg.app (.mk (op T))).toFunctor.mapIso e).hom) := by
      rw [hcomp b, hcomp a]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    change ((((lg ≫ liν) ≫ lnν).app (.mk (op T))).toFunctor.mapIso e).hom ≫
        ((assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app b ≫
          (((liν ≫ lnν).app (.mk (op T))).toFunctor.map
            ((μ.app (.mk (op T))).toNatTrans.app b))) =
      ((assocIsoV.hom.as.app (.mk (op T))).toNatTrans.app a ≫
          (((liν ≫ lnν).app (.mk (op T))).toFunctor.map
            ((μ.app (.mk (op T))).toNatTrans.app a))) ≫ (θV e).hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hassoc).trans
        ((Category.assoc _ _ _).trans
          ((congrArg _ hμ2).trans (Category.assoc _ _ _).symm)))
  have hff : ∀ (T : Scheme.{u}),
      ((ClosedSubstack.inclusionOver Y V.W).left.app (.mk (op T))).toFunctor.FullyFaithful :=
    fun T => closedSubstack_inclusionOver_fullyFaithful Y V.W (op T)
  have hηqθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((qSO.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
          (ηq.app (.mk (op T))).toNatTrans.app b =
        (ηq.app (.mk (op T))).toNatTrans.app a ≫ (θV e).hom := by
    intro T a b e
    apply (hff T).map_injective
    have hκ := hθκ e
    have hSig : ((((aW.nu.left ≫ factor.left) ≫ liY).app (.mk (op T))).toFunctor.mapIso e).hom ≫
          ((κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).hom.as.app (.mk (op T))).toNatTrans.app b =
        ((κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).hom.as.app (.mk (op T))).toNatTrans.app a ≫
          (((aW.nu.left ≫ (ClosedSubstack.inclusionOver X W.W).left ≫ p.left).app
            (.mk (op T))).toFunctor.mapIso e).hom := by
      have hκcomponent : ∀ x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)),
          ((κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).hom.as.app
            (.mk (op T))).toNatTrans.app x =
          (eZ.hom.as.app (.mk (op T))).toNatTrans.app
            ((aW.nu.left.app (.mk (op T))).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj x)) := by
        intro x
        set_option backward.isDefEq.respectTransparency false in
          simp [κstep2, κstep3, κstep4, κstep5, pf, A]
      rw [hκcomponent a, hκcomponent b]
      exact (eZ.hom.as.app (.mk (op T))).toNatTrans.naturality
        ((aW.nu.left.app (.mk (op T))).toFunctor.map e.hom)
    have hkaia : (κstep1.hom.as.app (.mk (op T))).toNatTrans.app a ≫
        (κstep1.inv.as.app (.mk (op T))).toNatTrans.app a = 𝟙 _ :=
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app a) κstep1.hom_inv_id
    have hkaia' : (κstep1.inv.as.app (.mk (op T))).toNatTrans.app a ≫
        (κstep1.hom.as.app (.mk (op T))).toNatTrans.app a = 𝟙 _ :=
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app a) κstep1.inv_hom_id
    have hkbib : (κstep1.hom.as.app (.mk (op T))).toNatTrans.app b ≫
        (κstep1.inv.as.app (.mk (op T))).toNatTrans.app b = 𝟙 _ :=
      congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app b) κstep1.hom_inv_id
    have ht : ((((liν ≫ lnν) ≫ liY).app (.mk (op T))).toFunctor.mapIso (θ e)).hom ≫
          (κstep1.hom.as.app (.mk (op T))).toNatTrans.app b =
        (κstep1.hom.as.app (.mk (op T))).toNatTrans.app a ≫
          ((((aW.nu.left ≫ factor.left) ≫ liY).app (.mk (op T))).toFunctor.mapIso e).hom := by
      haveI : IsIso ((κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).hom.as.app (.mk (op T)) |>.toNatTrans.app b) :=
        ⟨((κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).inv.as.app (.mk (op T))).toNatTrans.app b,
          congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app b)
            (κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).hom_inv_id,
          congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app b)
            (κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).inv_hom_id⟩
      apply (cancel_mono (((κstep2 ≪≫ κstep3 ≪≫ κstep4 ≪≫ κstep5).hom.as.app (.mk (op T))).toNatTrans.app b)).mp
      exact (Category.assoc _ _ _).trans
        (hκ.trans
        ((Category.assoc _ _ _).trans
        ((congrArg _ hSig.symm).trans
        (Category.assoc _ _ _).symm)))
    have key : ∀ {C : Type (u + 1)} [Category.{u} C] {P Q R S : C}
        {ka : P ⟶ R} {ia : R ⟶ P} {kb : Q ⟶ S} {ib : S ⟶ Q} {e : R ⟶ S} {t : P ⟶ Q},
        ka ≫ ia = 𝟙 P → ia ≫ ka = 𝟙 R → kb ≫ ib = 𝟙 Q → t ≫ kb = ka ≫ e →
        e ≫ ib = ia ≫ t := by
      intro C _ P Q R S ka ia kb ib e t hka hik hkb hkbt
      haveI : IsIso ka := ⟨ia, hka, hik⟩
      apply (cancel_epi ka).mp
      conv_lhs => rw [← Category.assoc, ← hkbt, Category.assoc, hkb, Category.comp_id]
      conv_rhs => rw [← Category.assoc, hka, Category.id_comp]
    have keyY := key hkaia hkaia' hkbib ht
    exact keyY
  obtain ⟨ηpq, hηpqiso, -⟩ :=
    StacksBridge.modification_unique_of_atlasAgreement A
      (closedSubstack_is_delignemumford Y V).isAlgebraicStack
      pSO qSO ψ' ηp ηq hηpiso hηqiso θV hηpθ hηqθ
  let q : StackOver.Hom aW.source aV.source :=
    (show aW.source.toOver ⟶ aV.source.toOver from
      gSO ≫ ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W)
  have hqiso : Nonempty ((show aW.source.X.toSchPseudofunctor ⟶
      (V.W.toStackOver Y).X.toSchPseudofunctor from qSO.left) ≅
      (show aW.source.X.toSchPseudofunctor ⟶
      (V.W.toStackOver Y).X.toSchPseudofunctor from pSO.left)) := by
    have hcompIso : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
        IsIso (ηpq.app T) := by
      intro ⟨T⟩
      cases T using Opposite.rec with
      | op T =>
        haveI : ∀ x, IsIso ((ηpq.app (.mk (op T))).toNatTrans.app x) := hηpqiso T
        exact Cat.Hom₂.isIso_of_isIso_app _
    let eApp (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :=
      @asIso _ _ _ _ (ηpq.app T) (hcompIso T)
    have e : (show aW.source.X.toSchPseudofunctor ⟶
        (V.W.toStackOver Y).X.toSchPseudofunctor from pSO.left) ≅
        (show aW.source.X.toSchPseudofunctor ⟶
        (V.W.toStackOver Y).X.toSchPseudofunctor from qSO.left) :=
      Pseudofunctor.StrongTrans.isoMk eApp (by
        intro a b f
        change _ ◁ ηpq.app b ≫ _ = _ ≫ ηpq.app a ▷ _
        exact ηpq.naturality f)
    exact ⟨e.symm⟩
  have hqproper : IsProperMorphismDMStacks
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q := by
    let hA : IsDeligneMumford aW.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack aW.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack aW.source := ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
      aW.sourceWhole.isFiniteType⟩
    let hQ : IsDeligneMumford aV.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack aV.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack aV.source := ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
      aV.sourceWhole.isFiniteType⟩
    let hV := closedSubstack_inherits_stack_properties Y V
    let hW := closedSubstack_inherits_stack_properties X W
    have hqSO : IsProperMorphismDMStacks hA hV qSO := by
      exact dmStackProperComposition hA hW hV aW.nu factor
        (normalization_morphism_proper X W aW) hfactor
    have hnu : IsProperMorphismDMStacks hQ hV aV.nu :=
      normalization_morphism_proper Y V aV
    let hP : IsDeligneMumford (StackOver.twoFibreProduct qSO aV.nu).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct qSO aV.nu) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct qSO aV.nu) := ⟨(product_separated_dm_stack qSO aV.nu hA.2.2 hV.2.2 hQ.2.2
        hA.2.1 hV.2.1 hQ.2.1 hA.1 hV.1 hQ.1).2,
      (product_separated_dm_stack qSO aV.nu hA.2.2 hV.2.2 hQ.2.2
        hA.2.1 hV.2.1 hQ.2.1 hA.1 hV.1 hQ.1).1,
      twoFibreProduct_finiteType qSO aV.nu hA.1 hV.1 hQ.1
        hA.2.1 hV.2.1 hQ.2.1 hA.2.2 hV.2.2 hQ.2.2⟩
    let ident : StackOver.Hom aW.source aW.source := 𝟙 aW.source.toOver
    let qL : aW.source.X.toSchPseudofunctor ⟶
        (V.W.toStackOver Y).X.toSchPseudofunctor := qSO.left
    let θgraph : (ident.left ≫ qSO.left : aW.source.X.toSchPseudofunctor ⟶
        (V.W.toStackOver Y).X.toSchPseudofunctor) ≅ (q.left ≫ aV.nu.left) := by
      change (𝟙 aW.source.X.toSchPseudofunctor ≫ qL) ≅ (q.left ≫ aV.nu.left)
      exact (λ_ qL) ≪≫ Classical.choice hqiso
    let graph := StackOver.twoFibreProductLiftWithCells qSO aV.nu ident q θgraph
    have hgraphProper : IsProperStack graph.1.left := by
      obtain ⟨δ, eA, eB, hcoh, hδ⟩ := hnu.2.2.1
      rw [StackOver.twoFibreProductLiftWithCells_left]
      exact graphIsProperStack_of_diagonal_isProper qSO.left aV.nu.left q.left θgraph
        δ eA eB hcoh hδ
    have hgraph : IsProperMorphismDMStacks hA hP graph.1 :=
      representableProperDM_morphism hA hP graph.1 hgraphProper
    have hsnd : IsProperMorphismDMStacks hP hQ
        (StackOver.twoFibreProductSnd qSO aV.nu) :=
      pullback_proper qSO aV.nu hA hV hQ hqSO
    let comp : StackOver.Hom aW.source aV.source :=
      (show aW.source.toOver ⟶ aV.source.toOver from
        graph.1 ≫ StackOver.twoFibreProductSnd qSO aV.nu)
    have hcomp : IsProperMorphismDMStacks hA hQ comp :=
      dmStackProperComposition hA hP hQ graph.1
        (StackOver.twoFibreProductSnd qSO aV.nu) hgraph hsnd
    exact dmStacks_iso_transfer_proper hA hQ graph.2.2 hcomp
  refine ⟨q, hqproper, ?_⟩
  exact hqiso

end HodgeAtoms.Stack
