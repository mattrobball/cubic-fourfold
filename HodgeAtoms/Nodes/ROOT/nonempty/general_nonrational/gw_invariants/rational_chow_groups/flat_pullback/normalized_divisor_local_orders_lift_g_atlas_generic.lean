module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.NoetherianSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_atlas_generic.birational_generic_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- An affine étale surjective atlas of the normalization source `N.source` whose component
generic points map, under `N.nu` followed by `fZ`, into the range of the birational-open point
map of `ν`: the atlas point map is open and surjective, the normalization point map has dense
range (it contains the dense birational open range), and `fZ` is dominant on coarse spaces by
the common chart, so generic points map to generic points at each step. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
      ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)))
    (c : (selectedCoarseDenseAffineOpen X Z).1 ⟶ (selectedCoarseDenseAffineOpen Y W).1)
    (C : Scheme.{u}) (i : C ⟶ (selectedCoarseDenseAffineOpen X Z).2.2.1)
    (j : C ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1)
    (hmod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen X Z).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
      (fZ.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left)))
    (hchart : yoneda.map i ≫ (selectedCoarseDenseAffineOpen X Z).2.2.2.1 ≫ c.left.hom =
      yoneda.map j ≫ (selectedCoarseDenseAffineOpen Y W).2.2.2.1)
    (hi_open : IsOpenImmersion i) (hi_dense : DenseRange i)
    (hC_int : IsIntegral C) (hi_dom : IsDominant i) (hj_dom : IsDominant j) :
    ∃ (U : Over (Spec (CommRingCat.of K)))
      (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ N.source),
      IsAffine U.left ∧ LocallyOfFiniteType U.hom ∧
        IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p.left ∧
        ∀ η : genericPoints U.left,
          StackPoints.ofScheme (p.left ≫ N.nu.left ≫ fZ.left) η.val ∈
            Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
              ν.birationalOpenMap.left)) := by
  classical
  obtain ⟨U, p, hUaff, hlft, hEt, hSurj⟩ :=
    exists_affine_etale_atlas N.source N.sourceWhole.isDeligneMumford
      N.sourceWhole.isFiniteType
  refine ⟨U, p, hUaff, hlft, hEt, hSurj, ?_⟩
  intro η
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
  have hgenSrc : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (StackPoints.ofScheme p.left η.val) Set.univ := by
    classical
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    have hSm : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
      refine ⟨hEt.1, hEt.2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := hEt.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩
    let Aatlas : SmoothAtlas N.source.X.toSchPseudofunctor := ⟨U.left, p.left, hSm, hSurj⟩
    have hcont : Continuous (fun s : U.left =>
        dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left s) :=
      smoothAtlas_pointOfScheme_continuous N.source.X Aatlas
    have hopen : IsOpenMap (fun s : U.left =>
        dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left s) :=
      smoothAtlas_pointOfScheme_isOpenMap N.source.X Aatlas
    have hφeq : (fun s : U.left => StackPoints.ofScheme p.left s) =
        (fun s : U.left =>
          dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left s) :=
      funext fun s => (dmFiniteTypeProperStacks_pointOfScheme p.left s).symm
    have hirrSrc : IrreducibleSpace (dmFiniteTypeProperStacks.points N.source.X) := by
      letI : TopologicalSpace
          (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
      haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        N.sourceWhole.irreducible
      obtain ⟨ι, hιemb, hιmk⟩ := N.sourceWhole.W.exists_isClosedEmbedding_points
      have hιsurj : Function.Surjective ι := by
        rintro y
        obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep y
        have hprop : N.sourceWhole.W.objects.prop ⟨op S⟩ x := by
          rw [N.source_is_whole]
          trivial
        refine ⟨Quot.mk _ ⟨S, hS, ⟨x, hprop⟩⟩, ?_⟩
        exact hιmk ⟨S, hS, ⟨x, hprop⟩⟩
      exact Function.Surjective.irreducibleSpace hιemb.continuous hιsurj
    haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points N.source.X) := hirrSrc
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.toOver.left
    haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points N.source.toOver.left) := hirrSrc
    letI : TopologicalSpace (StackPoints N.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.toOver.left
    haveI : IrreducibleSpace (StackPoints N.source.toOver.left) := hirrSrc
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
    have hsub : (fun s : U.left => StackPoints.ofScheme p.left s) '' o ⊆
        closure {StackPoints.ofScheme p.left η.val} := by
      rw [hφeq]
      have hstep1 : (fun s : U.left =>
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left s) '' o ⊆
          (fun s : U.left =>
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left s) ''
            closure {η.val} := by
        rintro y ⟨x, hx, rfl⟩
        exact ⟨x, ho_sub hx, rfl⟩
      have hstep2 : (fun s : U.left =>
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left s) ''
            closure {η.val} ⊆
          closure {StackPoints.ofScheme p.left η.val} := by
        have h2 := image_closure_subset_closure_image hcont (s := {η.val})
        refine h2.trans ?_
        rw [Set.image_singleton]
        have hpt : dmFiniteTypeProperStacks.pointOfScheme N.source.X U.left p.left η.val =
            StackPoints.ofScheme p.left η.val :=
          dmFiniteTypeProperStacks_pointOfScheme p.left η.val
        rw [hpt]
        exact fun _ hx => hx
      exact hstep1.trans hstep2
    have hφo_open : IsOpen ((fun s : U.left => StackPoints.ofScheme p.left s) '' o) := by
      rw [hφeq]
      exact hopen o ho_open
    have hφo_ne : ((fun s : U.left => StackPoints.ofScheme p.left s) '' o).Nonempty :=
      ho_ne.image _
    show closure {StackPoints.ofScheme p.left η.val} = Set.univ
    have hdense : Dense ((fun s : U.left => StackPoints.ofScheme p.left s) '' o) :=
      hφo_open.dense hφo_ne
    apply Set.eq_univ_of_forall
    intro y
    have hmem := closure_mono hsub (hdense y)
    rwa [closure_closure] at hmem
  have hdenseNu : @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (Set.range (stackPointsMap N.nu.left)) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    have hψeq : Classical.choose (points_map_continuous (Y := Z.W.toStack)
          N.birationalOpenMap.left)
        = stackPointsMap N.birationalOpenMap.left := by
      apply points_map_unique
      · intro T t s
        exact (Classical.choose_spec (points_map_continuous (Y := Z.W.toStack)
          N.birationalOpenMap.left)).2 T t s
      · intro T t s
        exact (congrArg (stackPointsMap N.birationalOpenMap.left)
            (dmFiniteTypeProperStacks_pointOfScheme t s)).trans
          ((stackPointsMap_ofScheme_comp t N.birationalOpenMap.left s).trans
            (dmFiniteTypeProperStacks_pointOfScheme
              (t.vcomp N.birationalOpenMap.left) s).symm)
    have hdenseJ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (Set.range (stackPointsMap N.birationalOpenMap.left)) :=
      hψeq ▸ N.birationalDense
    have hsub : Set.range (stackPointsMap N.birationalOpenMap.left)
        ⊆ Set.range (stackPointsMap N.nu.left) := by
      rintro y ⟨v, rfl⟩
      obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep v
      have hequiv : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left
            N.birationalOpenMap.left).app (.mk (op S))).toFunctor.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
          N.birationalProjectionEquivalence S
      haveI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left
            N.birationalOpenMap.left).app (.mk (op S))).toFunctor.IsEquivalence := hequiv
      let w := (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left
            N.birationalOpenMap.left).app (.mk (op S))).toFunctor.asEquivalence).inverse.obj x
      let e := (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} N.nu.left
            N.birationalOpenMap.left).app (.mk (op S))).toFunctor.asEquivalence).counitIso.app x
      refine ⟨Quot.mk _ ⟨S, hS, w.fst⟩, ?_⟩
      have hsound : (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨S, hS, (N.nu.left.app (.mk (op S))).toFunctor.obj w.fst⟩) =
          (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨S, hS,
              (N.birationalOpenMap.left.app (.mk (op S))).toFunctor.obj x⟩) := by
        refine Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
              (.mk (op S)))).app ((N.nu.left.app (.mk (op S))).toFunctor.obj w.fst) ≪≫
            (w.iso ≪≫ (N.birationalOpenMap.left.app (.mk (op S))).toFunctor.mapIso e) ≪≫
            (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
              (.mk (op S)))).symm.app
              ((N.birationalOpenMap.left.app (.mk (op S))).toFunctor.obj x)
      exact (stackPointsMap_mk N.nu.left S hS w.fst).trans
        (hsound.trans (stackPointsMap_mk N.birationalOpenMap.left S hS x).symm)
    exact hdenseJ.mono hsub
  have hdenseFZ : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (Set.range (stackPointsMap fZ.left)) := by
    classical
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver Y).X) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver Y).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Z.W.toStackOver X).X) :=
      dmFiniteTypeProperStacks.pointsTopology (Z.W.toStackOver X).X
    have hdenseHomeo : ∀ {α β : Type (u + 1)} [TopologicalSpace α] [TopologicalSpace β]
        (e : α ≃ₜ β) {s : Set α}, Dense s → Dense (e '' s) := by
      intro α β _ _ e s hs y
      have hmem : e (e.symm y) ∈ e '' closure s := ⟨e.symm y, hs _, rfl⟩
      rw [Homeomorph.image_closure] at hmem
      simpa using hmem
    obtain ⟨ez, hez⟩ := coarseMap_pointsHomeomorph
      (Z := Z.W.toStackOver X)
      ⟨(selectedCoarseDenseAffineOpen X Z).2.2.2.2.1,
       (selectedCoarseDenseAffineOpen X Z).2.2.2.2.2.1,
       (selectedCoarseDenseAffineOpen X Z).2.2.2.2.2.2.1⟩
      (selectedCoarseDenseAffineOpen X Z).1 (selectedCoarseDenseAffineOpen X Z).2.1
      (selectedCoarseDenseAffineOpen X Z).2.2.2.2.2.2.2.1
    obtain ⟨ew, hew⟩ := coarseMap_pointsHomeomorph
      (Z := W.W.toStackOver Y)
      ⟨(selectedCoarseDenseAffineOpen Y W).2.2.2.2.1,
       (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.1,
       (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.1⟩
      (selectedCoarseDenseAffineOpen Y W).1 (selectedCoarseDenseAffineOpen Y W).2.1
      (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.1
    obtain ⟨m⟩ := hmod2
    have hcompat : ∀ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        ew (stackPointsMap fZ.left (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) =
          Points.map c.left.hom (ez (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) := by
      intro a
      have hptEq : pt (selectedCoarseDenseAffineOpen Y W).1.left.obj
            (((selectedCoarseDenseAffineOpen Y W).2.1.left.app ⟨op a.S⟩).toFunctor.obj
              ((fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x)) =
          c.left.hom.app (op a.S) (pt (selectedCoarseDenseAffineOpen X Z).1.left.obj
            (((selectedCoarseDenseAffineOpen X Z).2.1.left.app ⟨op a.S⟩).toFunctor.obj a.x)) := by
        haveI : ∀ a, IsIso (m.app a) := fun a => by
          haveI : ∀ x, IsIso ((m.app a).toNatTrans.app x) := fun x => inferInstance
          exact Cat.Hom₂.isIso_of_isIso_app (m.app a)
        have hiso := (Cat.Hom.toNatIso (asIso (m.app (.mk (op a.S))))).app a.x
        have h1 := hom_eq (selectedCoarseDenseAffineOpen Y W).1.left.obj hiso.hom
        have e1 : pt (selectedCoarseDenseAffineOpen Y W).1.left.obj
              ((((selectedCoarseDenseAffineOpen X Z).2.1.left.vcomp
                (HodgeAtoms.Stack.ofPresheafHom c.left.hom)).app
                  (.mk (op a.S))).toFunctor.obj a.x) =
            c.left.hom.app (op a.S)
              (pt (selectedCoarseDenseAffineOpen X Z).1.left.obj
                (((selectedCoarseDenseAffineOpen X Z).2.1.left.app
                  (.mk (op a.S))).toFunctor.obj a.x)) := rfl
        have e2 : pt (selectedCoarseDenseAffineOpen Y W).1.left.obj
              (((fZ.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left).app
                  (.mk (op a.S))).toFunctor.obj a.x) =
            pt (selectedCoarseDenseAffineOpen Y W).1.left.obj
              (((selectedCoarseDenseAffineOpen Y W).2.1.left.app
                  (.mk (op a.S))).toFunctor.obj
                ((fZ.left.app (.mk (op a.S))).toFunctor.obj a.x)) := rfl
        exact e2.symm.trans (h1.symm.trans e1)
      calc ew (stackPointsMap fZ.left (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))
          = ew (Quot.mk _ ⟨a.S, a.isSpecOfField,
              (fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) :=
            congrArg ew (stackPointsMap_mk fZ.left a.S a.isSpecOfField a.x)
        _ = Points.mk ⟨a.S, a.isSpecOfField,
              pt (selectedCoarseDenseAffineOpen Y W).1.left.obj
                (((selectedCoarseDenseAffineOpen Y W).2.1.left.app ⟨op a.S⟩).toFunctor.obj
                  ((fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ :=
            hew ⟨a.S, a.isSpecOfField, (fZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
        _ = Points.mk ⟨a.S, a.isSpecOfField,
              c.left.hom.app (op a.S)
                (pt (selectedCoarseDenseAffineOpen X Z).1.left.obj
                  (((selectedCoarseDenseAffineOpen X Z).2.1.left.app
                    ⟨op a.S⟩).toFunctor.obj a.x))⟩ := by rw [hptEq]
        _ = Points.map c.left.hom (ez (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) := by
            rw [hez a, Points.map_mk]
    have hfun : (⇑ew ∘ stackPointsMap fZ.left) =
        (Points.map c.left.hom ∘ ⇑ez) := by
      funext q
      refine StackPoints.ind (fun a => ?_) q
      exact hcompat a
    have hdenseMapC : Dense (Set.range (Points.map c.left.hom)) := by
      have hsp_surj : ∀ (B : Scheme.{u}), Function.Surjective (schemePoint B) := by
        intro B q
        obtain ⟨a, rfl⟩ := Points.exists_rep q
        obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
        letI : Field K := hK.toField
        let φ : Spec K ⟶ B := e.inv ≫ a.x
        let x : B := φ (IsLocalRing.closedPoint K)
        have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K B φ
        let jB : a.S ⟶ Spec (B.residueField x) :=
          e.hom ≫ Spec.map (B.descResidueField (Scheme.stalkClosedPointTo φ))
        have hj : jB ≫ B.fromSpecResidueField x = a.x := by
          calc jB ≫ B.fromSpecResidueField x = e.hom ≫ φ := by
                simp only [jB, x, Category.assoc, hdesc]
            _ = a.x := by simp [φ]
        refine ⟨x, ?_⟩
        rw [schemePoint_eq]
        apply Points.sound
        exact ⟨a.S, a.isSpecOfField, jB, 𝟙 a.S, by simpa using hj⟩
      have hsp_cont : ∀ (B : Scheme.{u}), Continuous (schemePoint B) := by
        intro B
        have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj B)) (schemePoint B y)) :=
          continuous_iSup_rng (i := B)
            (continuous_iSup_rng (i := 𝟙 (yoneda.obj B)) continuous_coinduced_rng)
        simpa [pointsMap_id] using h
      have hmapYonedaJ : ∀ x : C, Points.map (yoneda.map j) (schemePoint C x) =
          schemePoint (selectedCoarseDenseAffineOpen Y W).2.2.1 (j x) := by
        intro x
        rw [schemePoint_eq, schemePoint_eq, Points.map_mk]
        apply Points.sound
        refine ⟨Spec (C.residueField x), IsSpecOfField.ofSpec _ (Field.toIsField _),
          𝟙 _, Spec.map (j.residueFieldMap x), ?_⟩
        simpa using (j.SpecMap_residueFieldMap_fromSpecResidueField x).symm
      have hdenseYonedaJ : Dense (Set.range (Points.map (yoneda.map j))) := by
        haveI := hj_dom
        have hdenseJ : DenseRange (⇑j) := IsDominant.denseRange
        have h1 : Dense (Set.range (schemePoint
            (selectedCoarseDenseAffineOpen Y W).2.2.1 ∘ ⇑j)) := by
          intro q
          obtain ⟨x, hx⟩ := hsp_surj _ q
          have hmem : x ∈ closure (Set.range ⇑j) := by
            rw [hdenseJ.closure_range]
            exact Set.mem_univ x
          have h2 := image_closure_subset_closure_image
            (hsp_cont (selectedCoarseDenseAffineOpen Y W).2.2.1) ⟨x, hmem, rfl⟩
          rw [Set.range_comp, ← hx]
          exact h2
        have hrange : Set.range (Points.map (yoneda.map j)) =
            Set.range (schemePoint (selectedCoarseDenseAffineOpen Y W).2.2.1 ∘ ⇑j) := by
          have hsurjC := hsp_surj C
          have h1 : Set.range (Points.map (yoneda.map j)) =
              Set.range (Points.map (yoneda.map j) ∘ schemePoint C) := by
            simp only [Set.range_comp, hsurjC.range_eq, Set.image_univ]
          rw [h1]
          congr 1
          funext x
          exact hmapYonedaJ x
        rwa [hrange]
      have hdenseComp : Dense (Set.range
          (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∘
            Points.map (yoneda.map j))) := by
        have hdenseOuter : Dense (Set.range
            (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1)) :=
          (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.2.2.2
        have hcontOuter : Continuous
            (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1) :=
          pointsMap_continuous _
        intro q
        have hsub : Set.range (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1) ⊆
            closure (Set.range (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∘
              Points.map (yoneda.map j))) := by
          rw [← Set.image_univ, ← hdenseYonedaJ.closure_eq, Set.range_comp]
          exact image_closure_subset_closure_image hcontOuter
        have hmem : q ∈ closure (Set.range
            (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1)) := by
          rw [hdenseOuter.closure_eq]
          exact Set.mem_univ q
        have hmem2 := closure_mono hsub hmem
        rwa [closure_closure] at hmem2
      have hsub2 : Set.range (Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∘
            Points.map (yoneda.map j)) ⊆ Set.range (Points.map c.left.hom) := by
        intro q hq
        obtain ⟨x, rfl⟩ := hq
        have hptEq : Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1
              (Points.map (yoneda.map j) x) =
            Points.map c.left.hom
              (Points.map (selectedCoarseDenseAffineOpen X Z).2.2.2.1
                (Points.map (yoneda.map i) x)) := by
          have h1 : Points.map (yoneda.map j ≫
                (selectedCoarseDenseAffineOpen Y W).2.2.2.1) x =
              Points.map ((yoneda.map i ≫ (selectedCoarseDenseAffineOpen X Z).2.2.2.1) ≫
                c.left.hom) x := congrArg (fun φ => Points.map φ x) hchart.symm
          exact (pointsMap_comp _ _ x).symm.trans (h1.trans
            ((pointsMap_comp _ _ x).trans (congrArg _ (pointsMap_comp _ _ x))))
        show Points.map (selectedCoarseDenseAffineOpen Y W).2.2.2.1
            (Points.map (yoneda.map j) x) ∈ Set.range (Points.map c.left.hom)
        rw [hptEq]
        exact ⟨_, rfl⟩
      exact hdenseComp.mono hsub2
    have h1 : Dense ((⇑ew ∘ stackPointsMap fZ.left) '' Set.univ) := by
      have hr : Set.range (⇑ew ∘ stackPointsMap fZ.left) =
          Set.range (Points.map c.left.hom) := by
        rw [hfun]
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨ez x, rfl⟩
        · rintro ⟨y', rfl⟩
          obtain ⟨x, hx⟩ := ez.surjective y'
          exact ⟨x, congrArg _ hx⟩
      rw [Set.image_univ, hr]
      exact hdenseMapC
    have h2 : Dense (⇑ew.symm '' ((⇑ew ∘ stackPointsMap fZ.left) '' Set.univ)) :=
      hdenseHomeo ew.symm h1
    have hset : ⇑ew.symm '' ((⇑ew ∘ stackPointsMap fZ.left) '' Set.univ) =
        Set.range (stackPointsMap fZ.left) := by
      rw [Set.image_image, Set.image_univ]
      congr 1
      funext q
      exact ew.left_inv _
    rwa [hset] at h2
  have hpt : StackPoints.ofScheme (p.left ≫ N.nu.left ≫ fZ.left) η.val =
      stackPointsMap fZ.left
        (stackPointsMap N.nu.left (StackPoints.ofScheme p.left η.val)) :=
    (stackPointsMap_ofScheme_comp (p.left.vcomp N.nu.left) fZ.left η.val).symm.trans
      (congrArg (stackPointsMap fZ.left)
        (stackPointsMap_ofScheme_comp p.left N.nu.left η.val).symm)
  rw [hpt]
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (Z.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (Z.W.toStackOver X).toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (W.W.toStackOver Y).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver Y).toOver.left
  have hgenZ : IsGenericPoint
      (stackPointsMap N.nu.left (StackPoints.ofScheme p.left η.val)) Set.univ := by
    have himg := hgenSrc.image (hcontMap N.nu.left)
    have h2 : closure (stackPointsMap N.nu.left '' Set.univ) = Set.univ := by
      rw [Set.image_univ]
      exact hdenseNu.closure_eq
    exact himg.trans h2
  have hgenW : IsGenericPoint
      (stackPointsMap fZ.left
        (stackPointsMap N.nu.left (StackPoints.ofScheme p.left η.val))) Set.univ := by
    have himg := hgenZ.image (hcontMap fZ.left)
    have h2 : closure (stackPointsMap fZ.left '' Set.univ) = Set.univ := by
      rw [Set.image_univ]
      exact hdenseFZ.closure_eq
    exact himg.trans h2
  exact flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic_birational_generic_mem_range
    W ν _ hgenW

end HodgeAtoms.Stack
