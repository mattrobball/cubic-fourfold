module
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stack_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.mixed_strata
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.mixed_slice_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import Mathlib.Topology.NoetherianSpace
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeDimensionOne.GenericFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Stacks.AlgebraicGeometry Stacks.Groupoids
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))
local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- Vanishing over a part of the quotient with finite stabilizers. -/
theorem rationalChow_subsingleton_of_finite_stabilizer_part {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S} (q : StackOver.Hom Q BT)
    (t : StackInGroupoids.Hom (schemeStack S) (StackOver.X BT))
    (E : Over S) [Smooth E.hom] [IsSeparated E.hom] [QuasiCompact E.hom]
    (e : E ⟶ a.pair.quotient)
    (hE : IsTwoCartesian (schemeStackMap E.hom) (schemeStackMap e.left) t a.classifying.left)
    {U : Over S} [IsSeparated U.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    (c : StackInGroupoids.Hom (schemeStack U.left) Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (θ : Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
      (StackOver.X BT).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.vcomp q.left) ((schemeStackMap U.hom).vcomp t)))
    (O : Set (StackPoints Q.X)) (G : GroupoidScheme S) (o : G.objects ⟶ U)
    [IsOpenImmersion o.left] (ho : ∀ x, x ∈ Set.range o.left ↔ StackPoints.ofScheme c x ∈ O)
    (hG : IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left)
      ((schemeStackMap o.left).vcomp c) ((schemeStackMap o.left).vcomp c))
    [QuasiCompact G.source.left] [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (stabilizer G).hom]
    {W : StackOver S} (hW : IsSeparatedDMFiniteType W) (w : StackOver.Hom W (a.mixed q))
    (hw : ∀ b, (w.left.app b).toFunctor.Full ∧ (w.left.app b).toFunctor.Faithful)
    (hO : ∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap w.left x) ∈ O)
    (hl : ∀ (N : Over S) [IsReduced N.left] (n : StackOver.Hom (stackOf N) (a.mixed q)),
      (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap n.left x) ∈ O) →
      ∃ m : StackOver.Hom (stackOf N) W, m.left.vcomp w.left = n.left)
    (j : ℤ) (hj : j < a.pair.dimension) :
    Subsingleton (rationalChowGroup W.X j) := by
  -- Composition of point maps.
  have hcompPt : ∀ {X Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
      (ψ : StackInGroupoids.Hom Y Z) (x : StackPoints X),
      stackPointsMap ψ (stackPointsMap φ x) = stackPointsMap (φ.vcomp ψ) x := by
    intro X Y Z φ ψ x
    have h := stackPointsMap_comp_of_iso φ ψ (φ.vcomp ψ) (Iso.refl _)
    exact congrFun h x
  -- Composition of morphisms over S.
  let hcompOver : ∀ {A B C : StackOver S} (p : StackOver.Hom A B) (q : StackOver.Hom B C),
      StackOver.Hom A C :=
    fun {A B C} p q => CategoryStruct.comp (X := A.toOver) (Y := B.toOver) (Z := C.toOver) p q
  -- Continuity of point maps, from the realization bundle characterization.
  have hcontMap : ∀ {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y),
      @Continuous _ _ (StackPoints.instTopologicalSpace X)
        (StackPoints.instTopologicalSpace Y) (stackPointsMap φ) := by
    intro X Y φ
    have hchoose : Classical.choose (points_map_continuous φ) = stackPointsMap φ := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        obtain ⟨Ss, hSs, y⟩ := p
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous φ)).2 ⟨Ss, hSs, y⟩
    rw [← hchoose]
    exact (Classical.choose_spec (points_map_continuous φ)).1
  -- Noetherian instances.
  haveI : IsNoetherian U.left :=
    Stacks.AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k U.hom
  haveI : IsNoetherian G.objects.left := isNoetherian_of_isOpenImmersion o.left
  haveI : IsNoetherian G.arrows.left :=
    Stacks.AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k
      (G.source.left ≫ o.left ≫ U.hom)
  -- The smooth atlas given by `c`.
  let A : SmoothAtlas Q.X.toSchPseudofunctor := ⟨U.left, c, hs, he⟩
  have hOpenC : IsOpenMap (StackPoints.ofScheme c) :=
    smoothAtlas_pointOfScheme_isOpenMap Q.X A
  have hContC : Continuous (StackPoints.ofScheme c) :=
    smoothAtlas_pointOfScheme_continuous Q.X A
  have hSurjC : Function.Surjective (StackPoints.ofScheme c) :=
    smoothAtlas_pointOfScheme_surjective Q.X A
  -- Points of Q are Noetherian, as a continuous surjective image of U.
  have hNoethQ : TopologicalSpace.NoetherianSpace (StackPoints Q.X) := by
    rw [TopologicalSpace.noetherianSpace_iff_opens]
    intro s
    have hpre : IsCompact (StackPoints.ofScheme c ⁻¹' (s : Set (StackPoints Q.X))) :=
      TopologicalSpace.NoetherianSpace.isCompact _
    rw [← Set.image_preimage_eq (s : Set (StackPoints Q.X)) hSurjC]
    exact hpre.image hContC
  haveI := hNoethQ
  haveI : TopologicalSpace.NoetherianSpace {x // x ∈ O} :=
    TopologicalSpace.NoetherianSpace.set O
  have hwf : WellFounded ((· < ·) :
      TopologicalSpace.Closeds {x // x ∈ O} → TopologicalSpace.Closeds {x // x ∈ O} → Prop) :=
    wellFounded_lt
  -- The projection from the groupoid objects to the subtype O.
  let π : G.objects.left → {x // x ∈ O} :=
    fun g => ⟨StackPoints.ofScheme c (o.left g), (ho (o.left g)).mp ⟨g, rfl⟩⟩
  have hπval : ∀ g, (π g).val = StackPoints.ofScheme c (o.left g) := fun g => rfl
  have hπcont : Continuous π := by
    refine Continuous.subtype_mk ?_ ?_
    exact hContC.comp (by fun_prop)
  have hπopen : IsOpenMap π := by
    refine IsOpenMap.subtype_mk ?_ ?_
    exact hOpenC.comp o.left.isOpenEmbedding.isOpenMap
  have hπsurj : Function.Surjective π := by
    rintro ⟨p, hpO⟩
    obtain ⟨u, hu⟩ := hSurjC p
    obtain ⟨g, hg⟩ := (ho u).mpr (hu ▸ hpO)
    refine ⟨g, ?_⟩
    apply Subtype.ext
    show StackPoints.ofScheme c (o.left g) = p
    rw [hg]
    exact hu
  have hπquot : Topology.IsQuotientMap π :=
    hπopen.isQuotientMap hπcont hπsurj
  have hπorbit : ∀ x y, π x = π y ↔
      ∃ a, G.source.left a = x ∧ G.target.left a = y := by
    intro x y
    have h1 : π x = π y ↔
        StackPoints.ofScheme ((schemeStackMap o.left).vcomp c) x =
          StackPoints.ofScheme ((schemeStackMap o.left).vcomp c) y := by
      rw [ofScheme_schemeStackMap_comp, ofScheme_schemeStackMap_comp]
      exact Subtype.ext_iff
    rw [h1]
    exact ofScheme_eq_iff_arrow ((schemeStackMap o.left).vcomp c) G.source.left
      G.target.left hG x y
  -- The predicate for the strata induction.
  refine rationalChow_subsingleton_of_mixed_strata a hwf
    (fun C Y => ∃ v : StackOver.Hom Y (a.mixed q),
      (∀ b, (v.left.app b).toFunctor.Full ∧ (v.left.app b).toFunctor.Faithful) ∧
      (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap v.left x) ∈
        Subtype.val '' (C : Set {x // x ∈ O})) ∧
      ∀ (N : Over S) [IsReduced N.left] (n : StackOver.Hom (stackOf N) (a.mixed q)),
        (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap n.left x) ∈
          Subtype.val '' (C : Set {x // x ∈ O})) →
        ∃ m : StackOver.Hom (stackOf N) Y, m.left.vcomp v.left = n.left) ?_ ⊤ W ?_ hW j hj
  · -- The induction step.
    intro C Y hCY hY hn
    obtain ⟨v, hv, hpt, hlift⟩ := hCY
    obtain ⟨x0⟩ := hn
    have hCne : (C : Set {x // x ∈ O}).Nonempty := by
      obtain ⟨s, hs, -⟩ := hpt x0
      exact ⟨s, hs⟩
    obtain ⟨C', hlt, B, iB, hred, himm, hBmem, P0, b0, a0, ha0, hfin⟩ :=
      exists_slice_finite_on_stratum G π hπquot hπorbit C hCne
    -- Convert the pullback form of finiteness to the tests form over G.objects.
    have htestsG : ∀ (D : Scheme.{u}) (d : D ⟶ G.objects.left),
        (∀ z, π (d z) ∈ (C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O})) →
        ∃ (Ysc : Scheme.{u}) (f : Ysc ⟶ D) (g : Ysc ⟶ B), IsFinite f ∧ Surjective f ∧
          IsTwoCartesian (schemeStackMap f) (schemeStackMap g)
            ((schemeStackMap d).vcomp ((schemeStackMap o.left).vcomp c))
            ((schemeStackMap iB).vcomp ((schemeStackMap o.left).vcomp c)) := by
      intro D d hd
      have h := isTwoCartesian_paste_left hG (schemePullbackIsTwoCartesian ha0.flip)
        (schemeStackMap_comp_eq a0 G.source.left) rfl
      obtain ⟨hfS, heS⟩ := hfin D d hd
      let r := a0 ≫ G.source.left
      refine ⟨_, pullback.snd r d, pullback.fst r d ≫ b0, hfS, heS, ?_⟩
      exact isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap h)
        (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback r d))
        (schemeStackMap_comp_eq _ _) rfl)
    -- The closed substack of Y over C'.
    obtain ⟨tQ, htQclosed, htQ⟩ := isClosed_induced_iff.mp C'.isClosed
    have hSyMem : ∀ y : StackPoints Y.X,
        stackPointsMap (a.toQuotient q).left (stackPointsMap v.left y) ∈ tQ ↔
        stackPointsMap (a.toQuotient q).left (stackPointsMap v.left y) ∈
          Subtype.val '' (C' : Set {x // x ∈ O}) := by
      intro y
      have hyO : stackPointsMap (a.toQuotient q).left (stackPointsMap v.left y) ∈ O := by
        obtain ⟨s, -, hs⟩ := hpt y
        rw [← hs]
        exact s.property
      constructor
      · intro hy
        have hmem : (⟨stackPointsMap (a.toQuotient q).left (stackPointsMap v.left y), hyO⟩ :
            {x // x ∈ O}) ∈ (C' : Set {x // x ∈ O}) := by
          rw [← htQ]
          exact hy
        exact ⟨_, hmem, rfl⟩
      · rintro ⟨s, hs, hrs⟩
        have hmem : s ∈ Subtype.val ⁻¹' tQ := by
          rw [htQ]
          exact hs
        rw [← hrs]
        exact hmem
    obtain ⟨Z, hZrange⟩ := exists_closedSubstack_with_point_range hY
      ((fun y => stackPointsMap (a.toQuotient q).left (stackPointsMap v.left y)) ⁻¹' tQ)
      (IsClosed.preimage ((hcontMap (a.toQuotient q).left).comp (hcontMap v.left)) htQclosed)
    have hptComp : ∀ {M : StackOver S} (m : StackOver.Hom M Y) (x : StackPoints M.X),
        stackPointsMap (a.toQuotient q).left
            (stackPointsMap v.left (stackPointsMap m.left x)) =
          stackPointsMap (a.toQuotient q).left (stackPointsMap (m.left.vcomp v.left) x) := by
      intro M m x
      rw [hcompPt m.left v.left x, hcompPt (m.left.vcomp v.left) (a.toQuotient q).left x]
    -- The predicate holds for the closed substack.
    have hPZ : ∃ vZ : StackOver.Hom (Z.toStackOver Y) (a.mixed q),
        (∀ b, (vZ.left.app b).toFunctor.Full ∧ (vZ.left.app b).toFunctor.Faithful) ∧
        (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap vZ.left x) ∈
          Subtype.val '' (C' : Set {x // x ∈ O})) ∧
        ∀ (N : Over S) [IsReduced N.left] (n : StackOver.Hom (stackOf N) (a.mixed q)),
          (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap n.left x) ∈
            Subtype.val '' (C' : Set {x // x ∈ O})) →
          ∃ m : StackOver.Hom (stackOf N) (Z.toStackOver Y), m.left.vcomp vZ.left = n.left := by
      refine ⟨hcompOver (Z.inclusionOver Y) v, ?_, ?_, ?_⟩
      · intro b
        haveI : ((Z.inclusionOver Y).left.app b).toFunctor.Full :=
          inferInstanceAs (Z.objects.prop b).ι.Full
        haveI : ((Z.inclusionOver Y).left.app b).toFunctor.Faithful :=
          inferInstanceAs (Z.objects.prop b).ι.Faithful
        obtain ⟨hf1, hf2⟩ := hv b
        haveI := hf1
        haveI := hf2
        constructor
        · exact inferInstanceAs
            (((Z.inclusionOver Y).left.app b).toFunctor.comp (v.left.app b).toFunctor).Full
        · exact inferInstanceAs
            (((Z.inclusionOver Y).left.app b).toFunctor.comp (v.left.app b).toFunctor).Faithful
      · intro x
        have hmem : stackPointsMap (Z.inclusionOver Y).left x ∈
            (fun y => stackPointsMap (a.toQuotient q).left (stackPointsMap v.left y)) ⁻¹' tQ :=
          hZrange ▸ ⟨x, rfl⟩
        have heq : stackPointsMap (a.toQuotient q).left
              (stackPointsMap ((hcompOver (Z.inclusionOver Y) v).left) x) =
            stackPointsMap (a.toQuotient q).left
              (stackPointsMap v.left (stackPointsMap (Z.inclusionOver Y).left x)) := by
          show stackPointsMap (a.toQuotient q).left
              (stackPointsMap ((Z.inclusionOver Y).left.vcomp v.left) x) = _
          exact congrArg _ (hcompPt _ _ x).symm
        rw [heq]
        exact (hSyMem _).mp hmem
      · intro N _ n hnZ
        obtain ⟨mY, hmY⟩ := hlift N n
          (fun x => Set.image_mono hlt.le (hnZ x))
        obtain ⟨mZ, hmZ⟩ := liftClosed_of_reduced_points Z mY (by
          intro x
          rw [hZrange]
          apply (hSyMem _).mpr
          rw [hptComp mY x, hmY]
          exact hnZ x)
        refine ⟨mZ, ?_⟩
        show mZ.left.vcomp ((Z.inclusionOver Y).left.vcomp v.left) = n.left
        rw [← strongTrans_vcomp_assoc, hmZ, hmY]
    -- The open complement satisfies the hypotheses of JOB 5.
    obtain ⟨-, hYopen, -, -, -, -, -⟩ := chowLocalizationSequence Y Z hY
    have hwopen : ∀ b, (((hcompOver (Z.openComplement Y).2 v).left.app b).toFunctor.Full ∧
        ((hcompOver (Z.openComplement Y).2 v).left.app b).toFunctor.Faithful) := by
      intro b
      haveI : ((Z.openComplement Y).2.left.app b).toFunctor.Full :=
        inferInstanceAs ((Z.openComplementObjects Y.X).prop b).ι.Full
      haveI : ((Z.openComplement Y).2.left.app b).toFunctor.Faithful :=
        inferInstanceAs ((Z.openComplementObjects Y.X).prop b).ι.Faithful
      obtain ⟨hf1, hf2⟩ := hv b
      haveI := hf1
      haveI := hf2
      constructor
      · exact inferInstanceAs
          (((Z.openComplement Y).2.left.app b).toFunctor.comp (v.left.app b).toFunctor).Full
      · exact inferInstanceAs
          (((Z.openComplement Y).2.left.app b).toFunctor.comp (v.left.app b).toFunctor).Faithful
    have hFopen : ∀ x, stackPointsMap (a.toQuotient q).left
          (stackPointsMap ((hcompOver (Z.openComplement Y).2 v).left) x) ∈
        Subtype.val '' ((C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O})) := by
      intro x
      have hmem : stackPointsMap (Z.openComplement Y).2.left x ∉
          Set.range (stackPointsMap (Z.inclusionOver Y).left) := by
        have h1 : stackPointsMap (Z.openComplement Y).2.left x ∈
            Set.range (stackPointsMap (Z.openComplement Y).2.left) := ⟨x, rfl⟩
        rw [range_openComplement_eq] at h1
        exact h1
      have hptnot : stackPointsMap (a.toQuotient q).left
            (stackPointsMap v.left (stackPointsMap (Z.openComplement Y).2.left x)) ∉
          Subtype.val '' (C' : Set {x // x ∈ O}) := by
        intro hcon
        apply hmem
        rw [hZrange]
        exact (hSyMem _).mpr hcon
      have heq : stackPointsMap (a.toQuotient q).left
            (stackPointsMap ((hcompOver (Z.openComplement Y).2 v).left) x) =
          stackPointsMap (a.toQuotient q).left
            (stackPointsMap v.left (stackPointsMap (Z.openComplement Y).2.left x)) := by
        show stackPointsMap (a.toQuotient q).left
            (stackPointsMap ((Z.openComplement Y).2.left.vcomp v.left) x) = _
        exact congrArg _ (hcompPt _ _ x).symm
      rw [heq]
      obtain ⟨s, hsC, hrs⟩ := hpt (stackPointsMap (Z.openComplement Y).2.left x)
      refine ⟨s, ⟨hsC, ?_⟩, hrs⟩
      intro hsC'
      exact hptnot ⟨s, hsC', hrs⟩
    have hlopen : ∀ (N : Over S) [IsReduced N.left] (n : StackOver.Hom (stackOf N) (a.mixed q)),
        (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap n.left x) ∈
          Subtype.val '' ((C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O}))) →
        ∃ m : StackOver.Hom (stackOf N) (Z.openComplement Y).1,
          m.left.vcomp ((hcompOver (Z.openComplement Y).2 v).left) = n.left := by
      intro N _ n hnF
      obtain ⟨mY, hmY⟩ := hlift N n
        (fun x => Set.image_mono Set.sdiff_subset (hnF x))
      obtain ⟨mO, hmO⟩ := liftOpenComplement_of_points Z mY (by
        intro x hxmem
        rw [hZrange] at hxmem
        have h1 : stackPointsMap (a.toQuotient q).left
              (stackPointsMap v.left (stackPointsMap mY.left x)) ∈
            Subtype.val '' (C' : Set {x // x ∈ O}) := (hSyMem _).mp hxmem
        rw [hptComp mY x, hmY] at h1
        obtain ⟨s1, hs1, hr1⟩ := h1
        obtain ⟨s2, hs2, hr2⟩ := hnF x
        have hseq : s1 = s2 := Subtype.ext (hr1.trans hr2.symm)
        subst hseq
        exact hs2.2 hs1)
      refine ⟨mO, ?_⟩
      show mO.left.vcomp ((Z.openComplement Y).2.left.vcomp v.left) = n.left
      rw [← strongTrans_vcomp_assoc, hmO, hmY]
    haveI : IsReduced B := hred
    haveI : IsImmersion (iB ≫ o.left) := by infer_instance
    have hBjob : ∀ b, StackPoints.ofScheme c ((iB ≫ o.left) b) ∈
        Subtype.val '' ((C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O})) := by
      intro b
      exact ⟨π (iB b), hBmem b, hπval (iB b)⟩
    have htestsjob : ∀ (D : Scheme.{u}) (d : D ⟶ U.left),
        (∀ z, StackPoints.ofScheme c (d z) ∈
          Subtype.val '' ((C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O}))) →
        ∃ (Ysc : Scheme.{u}) (f : Ysc ⟶ D) (g : Ysc ⟶ B), IsFinite f ∧ Surjective f ∧
          IsTwoCartesian (schemeStackMap f) (schemeStackMap g)
            ((schemeStackMap d).vcomp c) ((schemeStackMap (iB ≫ o.left)).vcomp c) := by
      intro D d hdF
      have hrange : Set.range d ⊆ Set.range o.left := by
        rintro _ ⟨z, rfl⟩
        apply (ho (d z)).mpr
        obtain ⟨s, -, hs⟩ := hdF z
        rw [← hs]
        exact s.property
      let d' := IsOpenImmersion.lift o.left d hrange
      have hd' : d' ≫ o.left = d := IsOpenImmersion.lift_fac o.left d hrange
      have hd'mem : ∀ z, π (d' z) ∈ (C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O}) := by
        intro z
        have hz : (π (d' z)).val ∈
            Subtype.val '' ((C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O})) := by
          rw [hπval]
          have hzz : o.left (d' z) = d z := by
            calc o.left (d' z) = (d' ≫ o.left) z := rfl
              _ = d z := by rw [hd']
          rw [hzz]
          exact hdF z
        obtain ⟨s, hs, hrs⟩ := hz
        have hπeq : π (d' z) = s := Subtype.ext hrs.symm
        rw [hπeq]
        exact hs
      obtain ⟨Ysc, f, g, hf, hsurj, hcartG⟩ := htestsG D d' hd'mem
      have e1 : (schemeStackMap d).vcomp c =
          (schemeStackMap d').vcomp ((schemeStackMap o.left).vcomp c) := by
        rw [← hd', schemeStackMap_comp_eq, strongTrans_vcomp_assoc]
      have e2 : (schemeStackMap (iB ≫ o.left)).vcomp c =
          (schemeStackMap iB).vcomp ((schemeStackMap o.left).vcomp c) := by
        rw [schemeStackMap_comp_eq, strongTrans_vcomp_assoc]
      exact ⟨Ysc, f, g, hf, hsurj, by rw [e1, e2]; exact hcartG⟩
    obtain ⟨Nopen, popen, hcover, hNopenDM, B', q', hB'DM, b', c', hcart'⟩ :=
      exists_mixed_slice_cover a q t E e hE c hs he θ B (iB ≫ o.left)
        (Subtype.val '' ((C : Set {x // x ∈ O}) \ (C' : Set {x // x ∈ O}))) hBjob htestsjob
        hYopen (hcompOver (Z.openComplement Y).2 v) hwopen hFopen hlopen
    exact ⟨Z, C', hlt, hPZ, Nopen, popen, hcover, hNopenDM, B', q', hB'DM, b', c', hcart'⟩
  · -- The top stratum is W.
    refine ⟨w, hw, fun x => ⟨⟨_, hO x⟩, Set.mem_univ _, rfl⟩, ?_⟩
    intro N _ n hn
    exact hl N n (fun x => by
      obtain ⟨s, -, hs⟩ := hn x
      rw [← hs]
      exact s.property)
end HodgeAtoms.Stack
