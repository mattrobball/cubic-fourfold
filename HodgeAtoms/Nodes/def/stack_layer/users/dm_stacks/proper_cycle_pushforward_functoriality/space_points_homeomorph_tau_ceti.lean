module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import StacksFrontier.AlgebraicGeometry.Spaces.Points
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsTopology
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.PointTopologyEtaleOpen

/-!
# Points of a restricted algebraic space are the TauCeti points of the presheaf

One-space step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data`:
let `F` be a TauCeti algebraic space over `Spec K` with an étale presentation whose scheme lies
in a big fppf site `B` containing `Spec K`, and `q : F ⟶ h_{Spec K}` its structure map. Then
the points of the restriction of `F` to the big fppf site of `Spec K` are homeomorphic to the
TauCeti points `|F|`, by the identity on field-valued representatives: a field-valued point
of the restriction with underlying section `x` over `Spec κ` goes to the class of `(Spec κ, x)`.

Proof route: both point spaces are quotients of the scheme points of the presenting scheme
`π.U` by the same kernel, for the common chart given by `π.a` on the TauCeti side and by the
section `x₀` of the restriction over the site object of `π.U` on the site side. The forward
kernel inclusion uses a common extension field in TauCeti points, i.e. a point of the
represented pullback of the étale presentation, whose residue field lies in `B` since that
pullback scheme maps monomorphically into the scheme pullback of `π.U` and the residue field
spectrum over `Spec K`; the reverse inclusion reads a common extension in the site as one in
TauCeti points. Continuity and openness on both sides are the usual chart arguments (étale
charts induce open maps on points on both sides), and the homeomorphism induced from the
common scheme points sends chart points to chart points; every field-valued class of the
restriction is a chart point after a common extension in the site, which gives the
representative formula.

In the parent `space_coarse_core_data` this is applied to the three coarse spaces `MX, MY,
MZ`; naturality for a map `φ : F ⟶ F'` over `Spec K` then follows from the representative
formula by quotient induction together with `StacksBridge.spaceRestrictionMap_app`, so the
same homeomorphism at `Y` intertwines both arrows there. Composing the inverse with
`coarseMap_pointsHomeomorph` gives the homeomorphisms `eX, eY, eZ` of the parent, pinned to
the coarse maps on field-valued points.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- The points of the restriction of `F` to the big fppf site of `Spec K` are homeomorphic
to the TauCeti points of `F`, by the identity on field-valued representatives: see the file
docstring. -/
@[blueprint "space_points_homeomorph_tau_ceti"]
theorem spacePointsHomeomorphTauCeti {K : Type u} [Field K] (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hk : B.Contains (Spec (CommRingCat.of K)))
    {F : SchemePresheaf.{u}} (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (π : EtalePresentation F) (hπ : B.Contains π.U) :
    ∃ e : @Homeomorph (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor)
      (Points F)
      (Stacks.AlgebraicGeometry.Space.pointTopology B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor)
      inferInstance,
    ∀ p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor,
      e (p.class B (Spec (CommRingCat.of K)) hk _) =
        Points.mk ⟨Spec (CommRingCat.of p.carrier),
          ⟨CommRingCat.of p.carrier, Field.toIsField p.carrier, ⟨Iso.refl _⟩⟩, p.value.1⟩ := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hk
  have isPullback_of_app : ∀ {P X₂ X₃ X₄ :
        (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk)ᵒᵖ ⥤ Type u}
      {t : P ⟶ X₂} {l : P ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}, t ≫ r = l ≫ b →
      (∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)) → IsPullback t l r b := by
    intro P X₂ X₃ X₄ t l r b w h
    refine IsPullback.of_isLimit' ⟨w⟩ ?_
    apply evaluationJointlyReflectsLimits
    intro T
    refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
    · exact cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · refine Cone.ext (Iso.refl _) ?_
      rintro (_ | _ | _)
      all_goals cat_disch
  have q_map_eq : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk}
      (x : (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor.obj
        (op X)) {W' : Scheme.{u}} (p : W' ⟶ ι.obj X),
      q.app (op W') (F.map p.op x.1) = p ≫ B.inclusion.map X.hom := by
    intro X x W' p
    rw [NatTrans.naturality_apply]
    change p ≫ q.app _ x.1 = _
    exact congrArg (p ≫ ·)
      ((StacksBridge.mem_spaceRestriction_iff B (Spec (CommRingCat.of K)) hk F q (op X) x.1).1
        x.2)
  let Vsite : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk :=
    Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hπ (yonedaEquiv (π.a ≫ q))
  let x₀ : (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor.obj
      (op Vsite) :=
    ⟨(yonedaEquiv (F := F) π.a : F.obj (op π.U)),
      (StacksBridge.mem_spaceRestriction_iff B (Spec (CommRingCat.of K)) hk F q (op Vsite) _).2
        rfl⟩
  have hx0 : x₀.1 = yonedaEquiv (F := F) π.a := rfl
  let chartS : yoneda.obj Vsite ⟶
      (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor :=
    yonedaEquiv.symm x₀
  let fT : π.U → Points F := fun v => Points.map π.a (schemePoint π.U v)
  let gS : π.U → Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
      (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor :=
    fun v => Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk _ chartS
      ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B (Spec (CommRingCat.of K)) hk Vsite).symm v)
  have restrict_pb : ∀ {T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk}
      (t : (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor.obj
        (op T))
      {W' : Scheme.{u}} (p₁ : W' ⟶ π.U)
      (p₂ : W' ⟶ ι.obj T)
      (hpb : IsPullback (yoneda.map p₁) (yoneda.map p₂)
        (yonedaEquiv.symm (yonedaEquiv (F := F) π.a)) (yonedaEquiv.symm t.1)),
      ∃ (W'' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk) (fst : W'' ⟶ Vsite)
        (snd : W'' ⟶ T),
        (∀ P : MorphismProperty Scheme.{u}, P p₂ → P (ι.map snd)) ∧
        IsPullback (yoneda.map fst) (yoneda.map snd) (yonedaEquiv.symm x₀)
          (yonedaEquiv.symm t) := by
    intro T t W' p₁ p₂ hpb
    have hw : F.map p₁.op x₀.1 = F.map p₂.op t.1 := by
      have hw' := hpb.w
      rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at hw'
      exact yonedaEquiv.symm.injective hw'
    have hq : p₁ ≫ B.inclusion.map Vsite.hom = p₂ ≫ B.inclusion.map T.hom := by
      rw [← q_map_eq x₀ p₁, ← q_map_eq t p₂, hw]
    have hW' : B.Contains W' := by
      let m := pullback.lift p₁ p₂ hq
      have hm : Mono m := ⟨fun {Z} k k' hk => by
        have e1 : k ≫ p₁ = k' ≫ p₁ := by
          simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
        have e2 : k ≫ p₂ = k' ≫ p₂ := by
          simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
        exact Types.ext_of_isPullback
          (hpb.map ((CategoryTheory.evaluation _ _).obj (op Z))) (x₁ := k) (y₁ := k') e1 e2⟩
      exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit m
        (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ Vsite.left.property T.left.property)
    let W'' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk :=
      Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hW' (p₂ ≫ B.inclusion.map T.hom)
    let snd : W'' ⟶ T := Over.homMk (ObjectProperty.homMk p₂) (B.inclusion.map_injective (by
      rw [Functor.map_comp]; rfl))
    let fst : W'' ⟶ Vsite := Over.homMk (ObjectProperty.homMk p₁) (B.inclusion.map_injective (by
      rw [Functor.map_comp]; exact hq))
    have hfst : ι.map fst = p₁ := rfl
    have hsnd : ι.map snd = p₂ := rfl
    refine ⟨W'', fst, snd, fun P hP => hP, ?_⟩
    have w : yoneda.map fst ≫ yonedaEquiv.symm x₀ =
        yoneda.map snd ≫ yonedaEquiv.symm t := by
      rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
      exact congrArg _ (Subtype.ext hw)
    refine isPullback_of_app w (fun Y => ?_)
    have hY := hpb.map ((CategoryTheory.evaluation _ _).obj (op (ι.obj Y.unop)))
    rw [Types.isPullback_iff]
    refine ⟨congrArg (fun φ => φ.app Y) w, ?_, ?_⟩
    · rintro h h' ⟨e₁, e₂⟩
      apply ι.map_injective
      refine Types.ext_of_isPullback hY ?_ ?_
      · change ι.map h ≫ p₁ = ι.map h' ≫ p₁
        rw [← hfst, ← ι.map_comp, ← ι.map_comp]
        exact congrArg ι.map e₁
      · change ι.map h ≫ p₂ = ι.map h' ≫ p₂
        rw [← hsnd, ← ι.map_comp, ← ι.map_comp]
        exact congrArg ι.map e₂
    · intro f g e
      have e' : F.map (ι.map f).op x₀.1 = F.map (ι.map g).op t.1 :=
        congrArg Subtype.val e
      obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY (ι.map f) (ι.map g) e'
      change k ≫ p₁ = ι.map f at hk₁
      change k ≫ p₂ = ι.map g at hk₂
      let h : Y.unop ⟶ W'' := Over.homMk (ObjectProperty.homMk k) (B.inclusion.map_injective (by
        rw [Functor.map_comp]
        change k ≫ p₂ ≫ B.inclusion.map T.hom = _
        rw [← Category.assoc, hk₂, ← Over.w g]
        rfl))
      refine ⟨h, ι.map_injective ?_, ι.map_injective ?_⟩
      · change ι.map (h ≫ fst) = ι.map f
        rw [ι.map_comp, hfst, ← hk₁]
        rfl
      · change ι.map (h ≫ snd) = ι.map g
        rw [ι.map_comp, hsnd, ← hk₂]
        rfl
  have chart_key : ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso],
      MorphismProperty.presheaf P π.a →
      MorphismProperty.presheaf (P.inverseImage ι) chartS := by
    intro P _ hP
    refine MorphismProperty.relative.of_exists (fun T g => ?_)
    obtain ⟨W', p₂, fstT, hpb⟩ := hP.rep (yonedaEquiv.symm (yonedaEquiv g).1)
    have hP2 := hP.property _ fstT p₂ hpb
    rw [← yoneda.map_preimage fstT] at hpb
    have hpb' : IsPullback (yoneda.map (yoneda.preimage fstT)) (yoneda.map p₂)
        (yonedaEquiv.symm (yonedaEquiv (F := F) π.a))
        (yonedaEquiv.symm (yonedaEquiv g).1) := by simpa using hpb
    obtain ⟨W'', fst, snd, hP', h⟩ := restrict_pb (yonedaEquiv g) (yoneda.preimage fstT) p₂ hpb'
    exact ⟨W'', yoneda.map fst, snd, by simpa using h, hP' P hP2⟩
  have hchartS_etale : MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Etale.{u}) ι) chartS :=
    chart_key _ π.isEtaleAtlas.etale
  have hchartS_surj : MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Surjective.{u}) ι) chartS :=
    chart_key _ π.isEtaleAtlas.surjective
  let tauFP : ∀ c : π.U, FieldPoint F := fun c =>
    ⟨Spec (π.U.residueField c), ⟨π.U.residueField c, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      π.a.app _ (π.U.fromSpecResidueField c)⟩
  have hfT : ∀ c, fT c = Points.mk (tauFP c) := by
    intro c
    show Points.map π.a (schemePoint π.U c) = Points.mk (tauFP c)
    simp [tauFP, schemePoint_eq, Points.map_mk]
  let stackFP : ∀ c : π.U, Stacks.AlgebraicGeometry.Space.FieldValuedPoint B (Spec (CommRingCat.of K)) hk
      (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor := fun c =>
    Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B (Spec (CommRingCat.of K)) hk _ chartS
      (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B (Spec (CommRingCat.of K)) hk Vsite c)
  have hgS : ∀ c, gS c = (stackFP c).class B (Spec (CommRingCat.of K)) hk _ := by
    intro c
    have h1 : (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B (Spec (CommRingCat.of K)) hk Vsite).symm c =
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B (Spec (CommRingCat.of K)) hk Vsite c).class
          B (Spec (CommRingCat.of K)) hk (yoneda.obj Vsite) := by
      apply (Stacks.AlgebraicGeometry.Space.bijective_pointsToScheme B (Spec (CommRingCat.of K)) hk Vsite).injective
      rw [← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Homeomorph.apply_symm_apply,
        Stacks.AlgebraicGeometry.Space.pointsToScheme_class, Stacks.AlgebraicGeometry.Space.schemePointRepresentative_point]
    show Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk _ chartS
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B (Spec (CommRingCat.of K)) hk Vsite).symm c) = _
    rw [h1, Stacks.AlgebraicGeometry.Space.pointsMap_class]
  have hrepMap : ∀ c : π.U, ι.map
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B (Spec (CommRingCat.of K)) hk Vsite c).value =
      π.U.fromSpecResidueField c := fun c => B.inclusion.map_preimage _
  have hrepToBase : ∀ c : π.U,
      (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B (Spec (CommRingCat.of K)) hk Vsite c).toBase =
        π.U.fromSpecResidueField c ≫ yonedaEquiv (π.a ≫ q) := by
    intro c
    have h0 : (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B (Spec (CommRingCat.of K)) hk Vsite c).toBase =
        B.inclusion.map (B.inclusion.preimage (X := B.obj (B.residueField_spec_contains
          Vsite.left.property c)) (Y := Vsite.left) (π.U.fromSpecResidueField c) ≫
          Vsite.hom) := rfl
    rw [h0, Functor.map_comp, B.inclusion.map_preimage]
    rfl
  have key : ∀ {T : Scheme.{u}} (f : T ⟶ π.U),
      F.map f.op (yonedaEquiv (F := F) π.a) = π.a.app (op T) f := by
    intro T f
    have h1 : yonedaEquiv (F := F) π.a = π.a.app (op π.U) (𝟙 π.U) := rfl
    simpa [h1] using (NatTrans.naturality_apply π.a f.op (𝟙 π.U)).symm
  have hin : ∀ c : π.U, F.map (π.U.fromSpecResidueField c).op (yonedaEquiv (F := F) π.a) =
      (stackFP c).value.1 := by
    intro c
    show F.map (π.U.fromSpecResidueField c).op (yonedaEquiv (F := F) π.a) =
      F.map (ι.map (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B (Spec (CommRingCat.of K)) hk Vsite
        c).value).op x₀.1
    exact (congrArg (fun φ => F.map φ.op (yonedaEquiv (F := F) π.a)) (hrepMap c)).symm
  have hschemePointCont : Continuous (schemePoint π.U) := by
    rw [show schemePoint π.U =
        fun y => Points.map (𝟙 (yoneda.obj π.U)) (schemePoint π.U y) from
        funext fun y => by rw [pointsMap_id]]
    exact continuous_iSup_rng (i := π.U)
      (continuous_iSup_rng (i := 𝟙 (yoneda.obj π.U)) continuous_coinduced_rng)
  have hfTcont : Continuous fT :=
    (pointsMap_continuous π.a).comp hschemePointCont
  have hfTopen : IsOpenMap fT := etale_points_isOpenMap π.a π.isEtaleAtlas.etale
  have hfTsurj : Function.Surjective fT := by
    show Function.Surjective (fun v : π.U => Points.map π.a (schemePoint π.U v))
    intro p
    induction p using Points.ind with
    | mk a =>
      haveI : Nonempty a.S := (isSpecOfField_subsingleton a.isSpecOfField).2
      let u : yoneda.obj a.S ⟶ F := yonedaEquiv.symm a.x
      obtain ⟨z, hz⟩ := ((π.isEtaleAtlas.surjective).property_snd u).surj
        (Classical.arbitrary a.S)
      have hw : yoneda.map ((π.isEtaleAtlas.surjective).rep.fst' u) ≫ π.a =
          yoneda.map ((π.isEtaleAtlas.surjective).rep.snd u) ≫ u := by
        simpa [(π.isEtaleAtlas.surjective).rep.map_fst' u] using
          (π.isEtaleAtlas.surjective).rep.w u
      refine ⟨(π.isEtaleAtlas.surjective).rep.fst' u z, ?_⟩
      calc Points.map π.a (schemePoint π.U ((π.isEtaleAtlas.surjective).rep.fst' u z))
          = Points.map (yoneda.map ((π.isEtaleAtlas.surjective).rep.fst' u) ≫ π.a)
              (schemePoint ((π.isEtaleAtlas.surjective).rep.pullback u) z) := by
            rw [pointsMap_comp, schemePoint_map]
        _ = Points.map (yoneda.map ((π.isEtaleAtlas.surjective).rep.snd u) ≫ u)
              (schemePoint ((π.isEtaleAtlas.surjective).rep.pullback u) z) := by rw [hw]
        _ = Points.map u (schemePoint a.S (Classical.arbitrary a.S)) := by
            rw [pointsMap_comp, schemePoint_map, hz]
        _ = Points.mk a := by
            rw [schemePoint_eq, Points.map_mk]
            apply (points_mk_eq_iff (a := ⟨Spec (a.S.residueField (Classical.arbitrary a.S)),
              ⟨a.S.residueField (Classical.arbitrary a.S), Field.toIsField _, ⟨Iso.refl _⟩⟩,
              u.app _ (a.S.fromSpecResidueField (Classical.arbitrary a.S))⟩) (b := a)).2
            refine ⟨Spec (a.S.residueField (Classical.arbitrary a.S)),
              ⟨a.S.residueField (Classical.arbitrary a.S), Field.toIsField _, ⟨Iso.refl _⟩⟩,
              𝟙 _, a.S.fromSpecResidueField (Classical.arbitrary a.S), ?_⟩
            simp [u]
  have hgScont : Continuous gS :=
    (Stacks.AlgebraicGeometry.Space.continuous_pointsMap B (Spec (CommRingCat.of K)) hk chartS).comp
      (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B (Spec (CommRingCat.of K)) hk Vsite).symm.continuous
  have hgSopen : IsOpenMap gS :=
    (Stacks.AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B (Spec (CommRingCat.of K)) hk chartS
      hchartS_etale).comp
      (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B (Spec (CommRingCat.of K)) hk Vsite).symm.isOpenMap
  have hgSsurj : Function.Surjective gS :=
    (Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B (Spec (CommRingCat.of K)) hk chartS
      hchartS_surj).comp
      (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B (Spec (CommRingCat.of K)) hk Vsite).symm.surjective
  have hker : ∀ c c' : π.U, fT c = fT c' ↔ gS c = gS c' := by
    intro c c'
    constructor
    · intro hTau
      simp only [hfT] at hTau
      simp only [hgS]
      obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.1 hTau
      let u : yoneda.obj (Spec (π.U.residueField c')) ⟶ F :=
        yonedaEquiv.symm (tauFP c').x
      have hnat : yoneda.map (i ≫ π.U.fromSpecResidueField c) ≫ π.a =
          yoneda.map j ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        calc π.a.app _ (i ≫ π.U.fromSpecResidueField c)
            = F.map i.op (π.a.app _ (π.U.fromSpecResidueField c)) :=
              NatTrans.naturality_apply π.a i.op _
          _ = F.map j.op (π.a.app _ (π.U.fromSpecResidueField c')) := hij
          _ = u.app _ j := by
              simp [u, tauFP, NatTrans.naturality_apply, yonedaEquiv_symm_naturality_left]
      let hπeta := π.isEtaleAtlas.etale
      let ℓ : L ⟶ hπeta.rep.pullback u :=
        hπeta.rep.lift' (i ≫ π.U.fromSpecResidueField c) j hnat
      haveI : Nonempty L := (isSpecOfField_subsingleton hL).2
      let z : hπeta.rep.pullback u := ℓ (Classical.arbitrary L)
      have hfstz : hπeta.rep.fst' u z = c := by
        rw [← Scheme.Hom.comp_apply ℓ (hπeta.rep.fst' u), hπeta.rep.lift'_fst]
        exact Scheme.fromSpecResidueField_apply c (i _)
      have hπq : π.a ≫ q = yoneda.map (yonedaEquiv (π.a ≫ q)) := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      have huq : q.app _ (π.a.app _ (π.U.fromSpecResidueField c')) =
          π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q) := by
        have e1 : π.a.app _ (π.U.fromSpecResidueField c') =
            F.map (π.U.fromSpecResidueField c').op (yonedaEquiv (F := F) π.a) :=
          (key _).symm
        refine (congrArg _ e1).trans ((NatTrans.naturality_apply q _ _).trans ?_)
        rw [show q.app _ (yonedaEquiv (F := F) π.a) = yonedaEquiv (π.a ≫ q) from
          (yonedaEquiv_comp π.a q).symm] <;> rfl
      have hu : u ≫ q = yoneda.map
          (π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q)) := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
          show yonedaEquiv u = (tauFP c').x from Equiv.apply_symm_apply _ _]
        exact huq
      have hcomp : hπeta.rep.fst' u ≫ yonedaEquiv (π.a ≫ q) =
          hπeta.rep.snd u ≫
            (π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q)) := by
        have hw : yoneda.map (hπeta.rep.fst' u) ≫ π.a =
            yoneda.map (hπeta.rep.snd u) ≫ u := by
          simpa [hπeta.rep.map_fst' u] using hπeta.rep.w u
        have hw2 : yoneda.map (hπeta.rep.fst' u) ≫ yoneda.map (yonedaEquiv (π.a ≫ q)) =
            yoneda.map (hπeta.rep.snd u) ≫
              yoneda.map (π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q)) := by
          have h2 := congrArg (· ≫ q) hw
          simpa [Category.assoc, hu, ← hπq] using h2
        exact yoneda.map_injective (by simpa only [← yoneda.map_comp] using hw2)
      have hR : B.Contains (hπeta.rep.pullback u) := by
        let m : (hπeta.rep.pullback u) ⟶ pullback (yonedaEquiv (π.a ≫ q))
            (π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q)) :=
          pullback.lift (hπeta.rep.fst' u) (hπeta.rep.snd u) hcomp
        haveI : Mono m := ⟨fun {T} k k' hk => by
          have e1 : k ≫ hπeta.rep.snd u = k' ≫ hπeta.rep.snd u := by
            simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
          have e2 : k ≫ hπeta.rep.fst' u = k' ≫ hπeta.rep.fst' u := by
            simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
          exact hπeta.rep.hom_ext' e2 e1⟩
        exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit m
          (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ (B.residueField_spec_contains hπ c'))
      let r : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor :=
        { carrier := (hπeta.rep.pullback u).residueField z
          contained := B.residueField_spec_contains hR z
          toBase := (hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u ≫
            yonedaEquiv (π.a ≫ q)
          value := ⟨π.a.app _
              ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u),
            (StacksBridge.mem_spaceRestriction_iff B (Spec (CommRingCat.of K)) hk F q _ _).2
              (by
                have e1 : π.a.app _
                    ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u) =
                    F.map ((hπeta.rep.pullback u).fromSpecResidueField z ≫
                      hπeta.rep.fst' u).op (yonedaEquiv (F := F) π.a) := (key _).symm
                have step : (yoneda.obj (Spec (CommRingCat.of K))).map
                      ((hπeta.rep.pullback u).fromSpecResidueField z ≫
                        hπeta.rep.fst' u).op
                      (q.app _ (yonedaEquiv (F := F) π.a)) =
                    ((hπeta.rep.pullback u).fromSpecResidueField z ≫
                      hπeta.rep.fst' u) ≫ yonedaEquiv (π.a ≫ q) := by
                  rw [show q.app _ (yonedaEquiv (F := F) π.a) =
                    yonedaEquiv (π.a ≫ q) from (yonedaEquiv_comp π.a q).symm] <;> rfl
                exact ((congrArg _ e1).trans (NatTrans.naturality_apply q _ _)).trans
                  (step.trans (Category.assoc _ _ _)))⟩ }
      obtain ⟨φc, hφc⟩ := Stacks.AlgebraicGeometry.exists_residueFieldHom_comp_fromSpecResidueField
        ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u) c
        (fun y => (Scheme.Hom.comp_apply _ _ y).trans
          ((congrArg (fun w => hπeta.rep.fst' u w)
            (Scheme.fromSpecResidueField_apply z y)).trans hfstz))
      obtain ⟨φc', hφc'⟩ :=
        Stacks.AlgebraicGeometry.exists_residueFieldHom_comp_fromSpecResidueField
          ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.snd u ≫
            π.U.fromSpecResidueField c') c'
          (fun y => (Scheme.Hom.comp_apply _ _ y).trans
            ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply c' _)))
      let σc : r.siteObject ⟶ (stackFP c).siteObject :=
        Over.homMk (ObjectProperty.homMk (Spec.map φc)) (B.inclusion.map_injective (by
          show Spec.map φc ≫ (stackFP c).toBase = r.toBase
          rw [show (stackFP c).toBase =
              π.U.fromSpecResidueField c ≫ yonedaEquiv (π.a ≫ q) from hrepToBase c]
          show Spec.map φc ≫ (π.U.fromSpecResidueField c ≫ yonedaEquiv (π.a ≫ q)) =
            (hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u ≫
              yonedaEquiv (π.a ≫ q)
          simp only [← Category.assoc, hφc] <;> exact rfl))
      have hσc'snd : (Spec.map φc' ≫ π.U.fromSpecResidueField c') ≫
            yonedaEquiv (π.a ≫ q) =
          (hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u ≫
            yonedaEquiv (π.a ≫ q) := by
        rw [hφc']
        calc ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.snd u ≫
              π.U.fromSpecResidueField c') ≫ yonedaEquiv (π.a ≫ q)
            = (hπeta.rep.pullback u).fromSpecResidueField z ≫
                ((hπeta.rep.snd u ≫ π.U.fromSpecResidueField c') ≫
                  yonedaEquiv (π.a ≫ q)) := Category.assoc _ _ _
          _ = (hπeta.rep.pullback u).fromSpecResidueField z ≫
                (hπeta.rep.snd u ≫ (π.U.fromSpecResidueField c' ≫
                  yonedaEquiv (π.a ≫ q))) := congrArg _ (Category.assoc _ _ _)
          _ = (hπeta.rep.pullback u).fromSpecResidueField z ≫
                (hπeta.rep.fst' u ≫ yonedaEquiv (π.a ≫ q)) := congrArg _ hcomp.symm
      let σc' : r.siteObject ⟶ (stackFP c').siteObject :=
        Over.homMk (ObjectProperty.homMk (Spec.map φc')) (B.inclusion.map_injective (by
          show Spec.map φc' ≫ (stackFP c').toBase = r.toBase
          rw [show (stackFP c').toBase =
              π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q) from hrepToBase c']
          show Spec.map φc' ≫ (π.U.fromSpecResidueField c' ≫ yonedaEquiv (π.a ≫ q)) =
            (hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u ≫
              yonedaEquiv (π.a ≫ q)
          simp only [← Category.assoc, hσc'snd] <;> exact rfl))
      have happπ : π.a.app _
            ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u) =
          π.a.app _ ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.snd u ≫
            π.U.fromSpecResidueField c') := by
        have hw : yoneda.map (hπeta.rep.fst' u) ≫ π.a =
            yoneda.map (hπeta.rep.snd u) ≫ u := by
          simpa [hπeta.rep.map_fst' u] using hπeta.rep.w u
        have happ0 := congrFun (congrArg (fun φ => φ.app (op (hπeta.rep.pullback u))) hw)
          (𝟙 (hπeta.rep.pullback u))
        simp only [NatTrans.comp_app, types_comp_apply, Function.comp_apply,
          yoneda_map_app, Category.id_comp] at happ0
        have e1 : π.a.app _
              ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u) =
            F.map ((hπeta.rep.pullback u).fromSpecResidueField z).op
              (π.a.app _ (hπeta.rep.fst' u)) :=
          NatTrans.naturality_apply π.a
            ((hπeta.rep.pullback u).fromSpecResidueField z).op (hπeta.rep.fst' u)
        have e2 : F.map ((hπeta.rep.pullback u).fromSpecResidueField z).op
              (u.app _ (hπeta.rep.snd u)) =
            π.a.app _ ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.snd u ≫
              π.U.fromSpecResidueField c') := by
          rw [yonedaEquiv_symm_app_apply]
          show F.map ((hπeta.rep.pullback u).fromSpecResidueField z).op
              (F.map (hπeta.rep.snd u).op
                (π.a.app _ (π.U.fromSpecResidueField c'))) = _
          rw [← types_comp_apply, ← Functor.map_comp, ← op_comp]
          exact (NatTrans.naturality_apply π.a _ _).symm
        exact e1.trans ((congrArg
          (F.map ((hπeta.rep.pullback u).fromSpecResidueField z).op) happ0).trans e2)
      refine (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B (Spec (CommRingCat.of K)) hk _
        (stackFP c) (stackFP c')).2 ⟨r, ⟨σc, ?_⟩, ⟨σc', ?_⟩⟩
      · refine Subtype.ext ?_
        show F.map (Spec.map φc).op (stackFP c).value.1 =
          π.a.app _ ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u)
        rw [← hin c, ← types_comp_apply, ← Functor.map_comp, ← op_comp, hφc, key] <;> rfl
      · refine Subtype.ext ?_
        show F.map (Spec.map φc').op (stackFP c').value.1 =
          π.a.app _ ((hπeta.rep.pullback u).fromSpecResidueField z ≫ hπeta.rep.fst' u)
        rw [← hin c', ← types_comp_apply, ← Functor.map_comp, ← op_comp, hφc', key, happπ] <;> rfl
    · intro hStk
      simp only [hgS] at hStk
      simp only [hfT]
      obtain ⟨r, ⟨fc, hfc⟩, ⟨fc', hfc'⟩⟩ :=
        (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B (Spec (CommRingCat.of K)) hk _
          (stackFP c) (stackFP c')).1 hStk
      refine (points_mk_eq_iff).2 ⟨Spec (.of r.carrier),
        ⟨CommRingCat.of r.carrier, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ι.map fc, ι.map fc', ?_⟩
      have h1 : F.map (ι.map fc).op (tauFP c).x = r.value.1 := by
        have e : (tauFP c).x =
            F.map (π.U.fromSpecResidueField c).op (yonedaEquiv (F := F) π.a) :=
          (key _).symm
        rw [e, hin c]
        exact congrArg Subtype.val hfc
      have h2 : F.map (ι.map fc').op (tauFP c').x = r.value.1 := by
        have e : (tauFP c').x =
            F.map (π.U.fromSpecResidueField c').op (yonedaEquiv (F := F) π.a) :=
          (key _).symm
        rw [e, hin c']
        exact congrArg Subtype.val hfc'
      exact h1.trans h2.symm
  obtain ⟨e, he⟩ : ∃ e : (Points F) ≃ₜ
      Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor,
      ∀ v : π.U, e (fT v) = gS v := by
    classical
    refine ⟨{ toFun := fun y => gS (hfTsurj y).choose,
              invFun := fun z => fT (hgSsurj z).choose,
              left_inv := ?_,
              right_inv := ?_,
              continuous_toFun := ?_,
              continuous_invFun := ?_ }, fun v => ?_⟩
    · intro y
      show fT (hgSsurj (gS (hfTsurj y).choose)).choose = y
      have h1 : fT (hgSsurj (gS (hfTsurj y).choose)).choose = fT (hfTsurj y).choose :=
        (hker _ _).2 (hgSsurj (gS (hfTsurj y).choose)).choose_spec
      rw [h1, (hfTsurj y).choose_spec]
    · intro z
      show gS (hfTsurj (fT (hgSsurj z).choose)).choose = z
      have h1 : gS (hfTsurj (fT (hgSsurj z).choose)).choose = gS (hgSsurj z).choose :=
        (hker _ _).1 (hfTsurj (fT (hgSsurj z).choose)).choose_spec
      rw [h1, (hgSsurj z).choose_spec]
    · apply ((hfTopen.isQuotientMap hfTcont hfTsurj).continuous_iff).2
      have hcomp : (fun y => gS (hfTsurj y).choose) ∘ fT = gS := by
        funext v
        exact (hker _ _).1 (hfTsurj (fT v)).choose_spec
      rw [hcomp]; exact hgScont
    · apply ((hgSopen.isQuotientMap hgScont hgSsurj).continuous_iff).2
      have hcomp : (fun z => fT (hgSsurj z).choose) ∘ gS = fT := by
        funext v
        exact (hker _ _).2 (hgSsurj (gS v)).choose_spec
      rw [hcomp]; exact hfTcont
    · exact (hker _ _).1 (hfTsurj (fT v)).choose_spec
  refine ⟨e.symm, ?_⟩
  intro p
  obtain ⟨c, hc⟩ := hgSsurj (p.class B (Spec (CommRingCat.of K)) hk _)
  have hsymm : e.symm (p.class B (Spec (CommRingCat.of K)) hk _) = fT c :=
    (e.symm_apply_eq).2 (hc.symm.trans (he c).symm)
  rw [hsymm, hfT c]
  obtain ⟨r, ⟨fc, hfc⟩, ⟨fp, hfp⟩⟩ :=
    (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B (Spec (CommRingCat.of K)) hk _
      (stackFP c) p).1 ((hgS c).symm.trans hc)
  refine (points_mk_eq_iff).2 ⟨Spec (.of r.carrier),
    ⟨CommRingCat.of r.carrier, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    ι.map fc, ι.map fp, ?_⟩
  have h1 : F.map (ι.map fc).op (tauFP c).x = r.value.1 := by
    have e1 : (tauFP c).x =
        F.map (π.U.fromSpecResidueField c).op (yonedaEquiv (F := F) π.a) :=
      (key _).symm
    rw [e1, hin c]
    exact congrArg Subtype.val hfc
  have h2 : F.map (ι.map fp).op p.value.1 = r.value.1 :=
    congrArg Subtype.val hfp
  exact h1.trans h2.symm

end HodgeAtoms.Stack
