module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_homeomorph_of_factors
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.PointsOfPullback
import StacksFrontier.AlgebraicGeometry.Spaces.PointsTopologyUnique

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-! Ported from `space_restriction_is_algebraic.lean` (same folder): the restriction of a
pullback square of presheaves on all schemes to the big fppf site. -/

section Port

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {W : Scheme.{u}} {hW : B.Contains W}
  {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj W}

/-- A commutative square of presheaves of sets which is a pullback at every object is a
pullback. -/
private theorem isPullback_of_app {C : Type*} [Category.{u} C] {P X₂ X₃ X₄ : Cᵒᵖ ⥤ Type u}
    {t : P ⟶ X₂} {l : P ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (w : t ≫ r = l ≫ b)
    (h : ∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)) : IsPullback t l r b := by
  refine IsPullback.of_isLimit' ⟨w⟩ ?_
  apply evaluationJointlyReflectsLimits
  intro T
  refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
  · exact cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · refine Cone.ext (Iso.refl _) ?_
    rintro (_ | _ | _)
    all_goals cat_disch

/-- The membership condition of a section of the restriction, applied to a restriction of it. -/
private theorem q_map_eq {X : Stacks.AlgebraicGeometry.BigFppfOver B W hW}
    (x : (spaceRestriction B W hW F q).toFunctor.obj (op X)) {W' : Scheme.{u}}
    (p : W' ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).obj X) :
    q.app (op W') (F.map p.op x.1) = p ≫ B.inclusion.map X.hom := by
  rw [NatTrans.naturality_apply]
  change p ≫ q.app _ x.1 = _
  exact congrArg (p ≫ ·) ((mem_spaceRestriction_iff B W hW F q (op X) x.1).1 x.2)

/-- A pullback square of presheaves on all schemes, of two sections of the restriction, restricts
to a pullback square on the big fppf site, with the same scheme and maps. -/
private theorem restrict_isPullback {X T : Stacks.AlgebraicGeometry.BigFppfOver B W hW}
    (x : (spaceRestriction B W hW F q).toFunctor.obj (op X))
    (t : (spaceRestriction B W hW F q).toFunctor.obj (op T))
    {W' : Scheme.{u}} (p₁ : W' ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).obj X)
    (p₂ : W' ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).obj T)
    (hpb : IsPullback (yoneda.map p₁) (yoneda.map p₂) (yonedaEquiv.symm x.1)
      (yonedaEquiv.symm t.1)) :
    ∃ (W'' : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (fst : W'' ⟶ X) (snd : W'' ⟶ T),
      (∀ P : MorphismProperty Scheme.{u}, P p₂ → P ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map snd)) ∧
      IsPullback (yoneda.map fst) (yoneda.map snd) (yonedaEquiv.symm x)
        (yonedaEquiv.symm t) := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW
  have hw : F.map p₁.op x.1 = F.map p₂.op t.1 := by
    have := hpb.w
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at this
    exact yonedaEquiv.symm.injective this
  have hq : p₁ ≫ B.inclusion.map X.hom = p₂ ≫ B.inclusion.map T.hom := by
    rw [← q_map_eq x p₁, ← q_map_eq t p₂, hw]
  have hW' : B.Contains W' := by
    let m := pullback.lift p₁ p₂ hq
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ p₁ = k' ≫ p₁ := by
        simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
      have e₂ : k ≫ p₂ = k' ≫ p₂ := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      exact Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z))) (x₁ := k) (y₁ := k')
        e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ X.left.property T.left.property)
  let W'' : Stacks.AlgebraicGeometry.BigFppfOver B W hW := Stacks.AlgebraicGeometry.siteObject B W hW hW' (p₂ ≫ B.inclusion.map T.hom)
  let snd : W'' ⟶ T := Over.homMk (ObjectProperty.homMk p₂) (B.inclusion.map_injective (by
    rw [Functor.map_comp]; rfl))
  let fst : W'' ⟶ X := Over.homMk (ObjectProperty.homMk p₁) (B.inclusion.map_injective (by
    rw [Functor.map_comp]; exact hq))
  have hfst : ι.map fst = p₁ := rfl
  have hsnd : ι.map snd = p₂ := rfl
  refine ⟨W'', fst, snd, fun P hP => hP, ?_⟩
  have w : yoneda.map fst ≫ yonedaEquiv.symm x = yoneda.map snd ≫ yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
    exact congrArg _ (Subtype.ext hw)
  refine isPullback_of_app w (fun Y => ?_)
  have hY := hpb.map ((evaluation _ _).obj (op (ι.obj Y.unop)))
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
    have e' : F.map (ι.map f).op x.1 = F.map (ι.map g).op t.1 := congrArg Subtype.val e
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

/-- The explicit chart of the restriction: the site object of `π.U` over `W` (through
`π.a ≫ q`) with section `yonedaEquiv π.a`, whose base changes on the site inherit every
morphism property of `π.a` on all schemes. -/
private theorem chart_key (π : EtalePresentation F) (hπ : B.Contains π.U) :
    ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso], MorphismProperty.presheaf P π.a →
      MorphismProperty.presheaf (P.inverseImage (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW))
        ((yonedaEquiv (F := (spaceRestriction B W hW F q).toFunctor)).symm
          (⟨(yonedaEquiv (F := F) π.a : F.obj (op π.U)),
          (mem_spaceRestriction_iff B W hW F q (op (Stacks.AlgebraicGeometry.siteObject B W hW hπ
            (yonedaEquiv (π.a ≫ q)))) _).2 rfl⟩ :
          (spaceRestriction B W hW F q).toFunctor.obj
            (op (Stacks.AlgebraicGeometry.siteObject B W hW hπ (yonedaEquiv (π.a ≫ q)))))) := by
  intro P _ hP
  refine MorphismProperty.relative.of_exists (fun T g => ?_)
  obtain ⟨W', p₂, fstT, hpb⟩ := hP.rep (yonedaEquiv.symm (yonedaEquiv g).1)
  have hP2 := hP.property _ fstT p₂ hpb
  rw [← yoneda.map_preimage fstT] at hpb
  have hpb' : IsPullback (yoneda.map (yoneda.preimage fstT)) (yoneda.map p₂)
      (yonedaEquiv.symm (yonedaEquiv (F := F) π.a))
      (yonedaEquiv.symm (yonedaEquiv g).1) := by simpa using hpb
  obtain ⟨W'', fst, snd, hP', h⟩ := restrict_isPullback
    (⟨(yonedaEquiv (F := F) π.a : F.obj (op π.U)),
      (mem_spaceRestriction_iff B W hW F q (op (Stacks.AlgebraicGeometry.siteObject B W hW hπ
        (yonedaEquiv (π.a ≫ q)))) _).2 rfl⟩ :
      (spaceRestriction B W hW F q).toFunctor.obj
        (op (Stacks.AlgebraicGeometry.siteObject B W hW hπ (yonedaEquiv (π.a ≫ q))))) (yonedaEquiv g) _ p₂ hpb'
  exact ⟨W'', yoneda.map fst, snd, by simpa using h, hP' P hP2⟩

end Port

/-- The point space of the functor of points of a scheme `T` is homeomorphic to `T` itself,
via `schemePoint`. Ported from `base_change_points_homeomorph.lean` (same folder). -/
private theorem schemePoint_homeomorph (T : Scheme.{u}) :
    ∃ e : ↥T ≃ₜ Points (yoneda.obj T), ∀ s, e s = schemePoint T s := by
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  let morOf : ∀ (a : FieldPoint (yoneda.obj T)), a.S ⟶ T := fun a => a.x
  let invFun : Points (yoneda.obj T) → ↥T :=
    Points.lift (fun a => letI := (hfield a.isSpecOfField).2; morOf a (Classical.arbitrary _)) (by
      rintro a b ⟨L, hL, i, j, hij⟩
      obtain ⟨hsub, hne⟩ := hfield hL
      obtain ⟨hsuba, _⟩ := hfield a.isSpecOfField
      obtain ⟨hsubb, _⟩ := hfield b.isSpecOfField
      letI := hne
      letI := hsuba
      letI := hsubb
      have hmor : i ≫ morOf a = j ≫ morOf b :=
        congrArg (fun z : (yoneda.obj T).obj (Opposite.op L) => (z : L ⟶ T)) hij
      calc morOf a (Classical.arbitrary a.S)
          = (i ≫ morOf a) (Classical.arbitrary L) := by
            have h1 : (Classical.arbitrary a.S) = i (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h1]
            rfl
        _ = (j ≫ morOf b) (Classical.arbitrary L) := by rw [hmor]
        _ = morOf b (Classical.arbitrary b.S) := by
            have h2 : (Classical.arbitrary b.S) = j (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h2]
            rfl)
  have hleft : Function.LeftInverse invFun (schemePoint T) := by
    intro s
    rw [schemePoint_eq]
    show Points.lift _ _ (Points.mk _) = s
    rw [Points.lift_mk]
    exact Scheme.fromSpecResidueField_apply _ _
  have hright : Function.RightInverse invFun (schemePoint T) := by
    intro x
    induction x using Points.ind with
    | mk a =>
      obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      let e : a.S ≅ Spec (CommRingCat.of K) := eK
      let f : Spec (CommRingCat.of K) ⟶ T := e.inv ≫ morOf a
      obtain ⟨hsuba, hnea⟩ := hfield a.isSpecOfField
      letI := hnea
      letI := hsuba
      have h1 : invFun (Points.mk a) = morOf a (Classical.arbitrary _) := by
        show Points.lift _ _ (Points.mk a) = _
        simp only [Points.lift_mk]
      rw [h1]
      set u : ↥T := morOf a (Classical.arbitrary _) with hu
      have hu2 : u = f (IsLocalRing.closedPoint K) := by
        have h1 : (Classical.arbitrary a.S) = e.inv (IsLocalRing.closedPoint K) :=
          Subsingleton.elim _ _
        show morOf a _ = (e.inv ≫ morOf a) _
        rw [h1]
        rfl
      rw [hu2]
      apply Points.sound
      refine ⟨a.S, a.isSpecOfField, e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f)),
        𝟙 a.S, ?_⟩
      have hmor : (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
            T.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = morOf a := by
        calc (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
              T.fromSpecResidueField (f (IsLocalRing.closedPoint K))
            = e.hom ≫ (Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f)) ≫
                T.fromSpecResidueField (f (IsLocalRing.closedPoint K))) := Category.assoc _ _ _
          _ = e.hom ≫ f := by
              rw [AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
          _ = morOf a := by
              show e.hom ≫ e.inv ≫ morOf a = _
              rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      show (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
          T.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = 𝟙 a.S ≫ morOf a
      rw [Category.id_comp]
      exact hmor
  have hform : ∀ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T) (y : W),
      Points.map u (schemePoint W y) = schemePoint T ((yoneda.preimage u) y) := by
    intro W u y
    have hu : u.app (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
        W.fromSpecResidueField y ≫ yoneda.preimage u := by
      have h1 : (yoneda.map (yoneda.preimage u)).app
            (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
          W.fromSpecResidueField y ≫ yoneda.preimage u := rfl
      rwa [yoneda.map_preimage] at h1
    show Points.map u (Points.mk ⟨Spec (W.residueField y),
        ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, W.fromSpecResidueField y⟩) = _
    rw [Points.map_mk, hu]
    apply Eq.symm
    apply Points.sound
    refine ⟨Spec (W.residueField y), ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map ((yoneda.preimage u).residueFieldMap y), 𝟙 _, ?_⟩
    show Spec.map ((yoneda.preimage u).residueFieldMap y) ≫
        T.fromSpecResidueField ((yoneda.preimage u) y) =
      𝟙 _ ≫ W.fromSpecResidueField y ≫ yoneda.preimage u
    rw [Category.id_comp]
    exact AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (yoneda.preimage u) y
  have htop : (inferInstance : TopologicalSpace (Points (yoneda.obj T))) =
      TopologicalSpace.coinduced (schemePoint T) inferInstance := by
    show (⨆ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T),
        TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
          inferInstance) = _
    apply le_antisymm
    · apply iSup_le
      intro W
      apply iSup_le
      intro u
      have hfun : (fun y : W => Points.map u (schemePoint W y)) =
          schemePoint T ∘ (yoneda.preimage u) := funext fun y => hform W u y
      rw [hfun]
      exact (coinduced_compose).symm.le.trans
          (coinduced_mono
            (continuous_iff_coinduced_le.mp (yoneda.preimage u).continuous))
    · calc TopologicalSpace.coinduced (schemePoint T) inferInstance
          = TopologicalSpace.coinduced (fun y : T => Points.map (𝟙 _) (schemePoint T y))
              inferInstance := by
            congr 1
            exact (funext fun y => pointsMap_id _ _).symm
        _ ≤ ⨆ u : yoneda.obj T ⟶ yoneda.obj T,
              TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
                inferInstance :=
            le_iSup (fun u : yoneda.obj T ⟶ yoneda.obj T =>
              TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
                inferInstance) (𝟙 (yoneda.obj T))
        _ ≤ _ := le_iSup (fun W : Scheme.{u} => ⨆ u : yoneda.obj W ⟶ yoneda.obj T,
              TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
                inferInstance) T
  have hbij : Function.Bijective (schemePoint T) :=
    ⟨hleft.injective, hright.surjective⟩
  refine ⟨(Equiv.ofBijective (schemePoint T) hbij).toHomeomorphOfContinuousOpen
    (by
      have hc : @Continuous _ _ _ (TopologicalSpace.coinduced (schemePoint T) inferInstance)
          (schemePoint T) := continuous_coinduced_rng
      rwa [← htop] at hc) (by
      intro V hV
      have ho : @IsOpen _ (TopologicalSpace.coinduced (schemePoint T) inferInstance)
          (schemePoint T '' V) := by
        show IsOpen (schemePoint T ⁻¹' (schemePoint T '' V))
        rwa [hleft.injective.preimage_image]
      rwa [← htop] at ho), fun s => rfl⟩

/-- An étale morphism from a scheme is open on TauCeti points: the image of an open
subset of the scheme is open in the point space. -/
private theorem isOpenMap_pointsMap_of_presheaf_etale {M : SchemePresheaf.{u}} {V : Scheme.{u}}
    (f : yoneda.obj V ⟶ M) (hf : MorphismProperty.presheaf (@Etale.{u}) f) :
    IsOpenMap (fun v => Points.map f (schemePoint V v)) := by
  intro U hU
  rw [isOpen_iSup_iff]
  intro W
  rw [isOpen_iSup_iff]
  intro u
  rw [isOpen_coinduced]
  have hset : (fun y : W => Points.map u (schemePoint W y)) ⁻¹'
        ((fun v => Points.map f (schemePoint V v)) '' U) =
      hf.rep.snd u '' (hf.rep.fst' u ⁻¹' U) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨v, hv, hEq⟩
      obtain ⟨L, hL, i, j, he⟩ := (points_mk_eq_iff (X := M)
        (a := ⟨Spec (V.residueField v), ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          f.app _ (V.fromSpecResidueField v)⟩)
        (b := ⟨Spec (W.residueField y), ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ (W.fromSpecResidueField y)⟩)).1 (by
        simpa only [schemePoint_eq, Points.map_mk] using hEq)
      have hEq' : f.app (op L) (i ≫ V.fromSpecResidueField v) =
          u.app (op L) (j ≫ W.fromSpecResidueField y) := by
        calc f.app (op L) (i ≫ V.fromSpecResidueField v)
            = f.app (op L) ((yoneda.obj V).map i.op (V.fromSpecResidueField v)) := by simp
          _ = M.map i.op (f.app _ (V.fromSpecResidueField v)) :=
              f.naturality_apply i.op _
          _ = M.map j.op (u.app _ (W.fromSpecResidueField y)) := he
          _ = u.app (op L) ((yoneda.obj W).map j.op (W.fromSpecResidueField y)) :=
              (u.naturality_apply j.op _).symm
          _ = u.app (op L) (j ≫ W.fromSpecResidueField y) := by simp
      have hnat : yoneda.map (i ≫ V.fromSpecResidueField v) ≫ f =
          yoneda.map (j ≫ W.fromSpecResidueField y) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq'
      let ℓ : L ⟶ hf.rep.pullback u :=
        hf.rep.lift' (i ≫ V.fromSpecResidueField v) (j ≫ W.fromSpecResidueField y) hnat
      let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
      refine ⟨ℓ pt, ?_, ?_⟩
      · rw [← Scheme.Hom.comp_apply ℓ (hf.rep.fst' u),
          hf.rep.lift'_fst (i ≫ V.fromSpecResidueField v) (j ≫ W.fromSpecResidueField y) hnat]
        show V.fromSpecResidueField v (i pt) ∈ U
        rw [Scheme.fromSpecResidueField_apply]
        exact hv
      · rw [← Scheme.Hom.comp_apply ℓ (hf.rep.snd u),
          hf.rep.lift'_snd (i ≫ V.fromSpecResidueField v) (j ≫ W.fromSpecResidueField y) hnat]
        exact Scheme.fromSpecResidueField_apply y (j pt)
    · rintro ⟨r, hr, rfl⟩
      refine ⟨hf.rep.fst' u r, hr, ?_⟩
      have hw : yoneda.map (hf.rep.fst' u) ≫ f = yoneda.map (hf.rep.snd u) ≫ u := by
        simpa [hf.rep.map_fst' u] using hf.rep.w u
      calc Points.map f (schemePoint V (hf.rep.fst' u r))
          = Points.map (yoneda.map (hf.rep.fst' u) ≫ f) (schemePoint (hf.rep.pullback u) r) := by
            rw [pointsMap_comp, schemePoint_map]
        _ = Points.map (yoneda.map (hf.rep.snd u) ≫ u) (schemePoint (hf.rep.pullback u) r) := by
            rw [hw]
        _ = Points.map u (schemePoint W (hf.rep.snd u r)) := by
            rw [pointsMap_comp, schemePoint_map]
  rw [hset]
  haveI : Etale (hf.rep.snd u) := hf.property_snd u
  exact (hf.rep.snd u).isOpenMap _ (hU.preimage (hf.rep.fst' u).continuous)

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

section StacksOpen

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

/-- An étale chart from a site scheme is open on StacksFrontier points, provided every
represented base change of the chart is represented by a scheme with étale projection to
the base scheme. -/
private theorem isOpenMap_pointsMap_of_isPullback_etale {W : Scheme.{u}} {hW : B.Contains W}
    {P' : (Stacks.AlgebraicGeometry.BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {Csite : Stacks.AlgebraicGeometry.BigFppfOver B W hW}
    (chart : yoneda.obj Csite ⟶ P')
    (hrep : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (a : yoneda.obj T ⟶ P'),
      ∃ (R : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (toC : R ⟶ Csite) (toT : R ⟶ T),
        IsPullback (yoneda.map toC) (yoneda.map toT) chart a ∧
        Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toT)) :
    @IsOpenMap _ _ inferInstance (Stacks.AlgebraicGeometry.Space.pointTopology B W hW P')
      (fun c => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chart
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c)) := by
  intro V hV
  rw [Stacks.AlgebraicGeometry.Space.isOpen_pointTopology_iff]
  intro T a
  obtain ⟨R, toC, toT, hpb, het⟩ := hrep T a
  rw [Stacks.AlgebraicGeometry.Space.isSchemeOpen_iff_exists_preimage]
  haveI := het
  refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toT ''
    (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toC) ⁻¹' V),
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toT).isOpenMap _
      (hV.preimage ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toC).continuous), ?_⟩
  ext x
  have hsymm : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (c : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).obj U),
      Stacks.AlgebraicGeometry.Space.pointsToScheme B W hW U ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW U).symm c) = c := by
    intro U c
    rw [← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Homeomorph.apply_symm_apply]
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨r0, hr0, hr0eq⟩
    have hwT : Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (yoneda.map toT)
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW R).symm r0) = x :=
      (Stacks.AlgebraicGeometry.Space.bijective_pointsToScheme B W hW T).injective (by
        rw [Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap, hsymm, hr0eq])
    have hwC : Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (yoneda.map toC)
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW R).symm r0) =
        (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm
          (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toC) r0) :=
      (Stacks.AlgebraicGeometry.Space.bijective_pointsToScheme B W hW Csite).injective (by
        rw [Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap, hsymm, hsymm])
    refine ⟨((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toC) r0, hr0, ?_⟩
    rw [← hwC]
    show (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chart ∘ Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (yoneda.map toC))
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW R).symm r0) = Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ a x
    rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp, hpb.w, Stacks.AlgebraicGeometry.Space.pointsMap_comp, Function.comp_apply, hwT]
  · rintro ⟨c, hcV, hc⟩
    obtain ⟨w, hwC, hwT⟩ := Stacks.AlgebraicGeometry.Space.exists_point_of_isPullback_presheaf B W hW hpb
      ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c) x hc
    refine ⟨Stacks.AlgebraicGeometry.Space.pointsToScheme B W hW R w, ?_, ?_⟩
    · rw [← Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap, hwC, hsymm]
      exact hcV
    · rw [← Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap, hwT]

end StacksOpen

/-- Kernel comparison, TauCeti-to-Stacks direction: if two chart points have equal images
in the TauCeti points of the fibre product, a common field-valued extension over the chart
gives a common StacksFrontier extension. -/
private theorem kernel_fw (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (W : Scheme.{u}) (hW : B.Contains W)
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj W) (π : EtalePresentation F)
    (hπ : B.Contains π.U) (Z : Stacks.AlgebraicGeometry.BigFppfOver B W hW)
    (g : yoneda.obj Z ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hW)))) :
    let C : Scheme.{u} := pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom
    let Csite : Stacks.AlgebraicGeometry.BigFppfOver B W hW :=
      Stacks.AlgebraicGeometry.siteObject B W hW (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ Z.left.property)
        (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom ≫ Z.hom.hom)
    let Vsite : Stacks.AlgebraicGeometry.BigFppfOver B W hW := Stacks.AlgebraicGeometry.siteObject B W hW hπ (yonedaEquiv (π.a ≫ q))
    let projV : Csite ⟶ Vsite :=
      Over.homMk (ObjectProperty.homMk (pullback.fst _ _))
        (B.inclusion.map_injective (by
          rw [Functor.map_comp]
          show pullback.fst _ _ ≫ yonedaEquiv (π.a ≫ q) = pullback.snd _ _ ≫ Z.hom.hom
          exact pullback.condition))
    let projZ : Csite ⟶ Z :=
      Over.homMk (ObjectProperty.homMk (pullback.snd _ _))
        (B.inclusion.map_injective (by
          rw [Functor.map_comp]
          show pullback.snd _ _ ≫ Z.hom.hom = pullback.snd _ _ ≫ Z.hom.hom
          rfl))
    ∀ (x₀ : (spaceRestriction B W hW F q).toFunctor.obj (op Vsite))
      (chartT : yoneda.obj C ⟶ pullback q (yoneda.map Z.hom.hom))
      (chartS : yoneda.obj Csite ⟶ pullback g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
      (hTeta : MorphismProperty.presheaf (@Etale.{u}) chartT)
      (hchartTfst : chartT ≫ pullback.fst q (yoneda.map Z.hom.hom) =
        yoneda.map (pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom) ≫ π.a)
      (hchartTsnd : chartT ≫ pullback.snd q (yoneda.map Z.hom.hom) =
        yoneda.map (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom))
      (hchartSfst : chartS ≫ pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
        yoneda.map projZ)
      (hchartSsnd : chartS ≫ pullback.snd g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
        yoneda.map projV ≫ yonedaEquiv.symm x₀)
      (htoV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projV =
        pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom)
      (htoZ' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projZ =
        pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom)
      (hrepMap : ∀ c : C, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value =
          C.fromSpecResidueField c)
      (hrepToBase : ∀ c : C, (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).toBase =
        C.fromSpecResidueField c ≫ pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom ≫
          Z.hom.hom)
      (hx0 : x₀.1 = yonedaEquiv (F := F) π.a),
      ∀ c c' : C,
      (fun v => Points.map chartT (schemePoint C v)) c =
          (fun v => Points.map chartT (schemePoint C v)) c' →
        (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
          ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c =
          (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c' := by
  intro C Csite Vsite projV projZ x₀ chartT chartS hTeta hchartTfst hchartTsnd hchartSfst
    hchartSsnd htoV htoZ' hrepMap hrepToBase hx0
  let tauFP : ∀ c : (pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom : Scheme.{u}), FieldPoint (pullback q (yoneda.map Z.hom.hom)) := fun c =>
    ⟨Spec (C.residueField c), ⟨C.residueField c, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      chartT.app _ (C.fromSpecResidueField c)⟩
  have hfT : ∀ c, Points.map chartT (schemePoint C c) = Points.mk (tauFP c) := by
    intro c
    simp [tauFP, schemePoint_eq, Points.map_mk]
  let stackFP : ∀ c : (pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom : Scheme.{u}), Stacks.AlgebraicGeometry.Space.FieldValuedPoint B W hW
      (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) := fun c =>
    Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B W hW _ chartS (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c)
  have hgS : ∀ c, Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c) =
      (stackFP c).class B W hW _ := by
    intro c
    have h1 : (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c =
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).class B W hW (yoneda.obj Csite) := by
      apply (Stacks.AlgebraicGeometry.Space.bijective_pointsToScheme B W hW Csite).injective
      rw [← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Homeomorph.apply_symm_apply,
        Stacks.AlgebraicGeometry.Space.pointsToScheme_class, Stacks.AlgebraicGeometry.Space.schemePointRepresentative_point]
    rw [h1, Stacks.AlgebraicGeometry.Space.pointsMap_class]
  have key : ∀ {T : Scheme.{u}} (f : T ⟶ π.U),
      F.map f.op (yonedaEquiv (F := F) π.a) = π.a.app (op T) f := by
    intro T f
    have h1 : yonedaEquiv (F := F) π.a = π.a.app (op π.U) (𝟙 π.U) := rfl
    simpa [h1] using (NatTrans.naturality_apply π.a f.op (𝟙 π.U)).symm
  intro c c' hTau
  simp only [hfT] at hTau
  simp only [hgS]
  obtain ⟨L, hL, i, j, hij⟩ := (points_mk_eq_iff).1 hTau
  let u : yoneda.obj (Spec (C.residueField c')) ⟶ pullback q (yoneda.map Z.hom.hom) :=
    yonedaEquiv.symm (tauFP c').x
  have hnat : yoneda.map (i ≫ C.fromSpecResidueField c) ≫ chartT =
      yoneda.map j ≫ u := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    calc chartT.app _ (i ≫ C.fromSpecResidueField c)
        = (pullback q (yoneda.map Z.hom.hom)).map i.op (chartT.app _ (C.fromSpecResidueField c)) :=
          NatTrans.naturality_apply chartT i.op _
      _ = (pullback q (yoneda.map Z.hom.hom)).map j.op (chartT.app _ (C.fromSpecResidueField c')) :=
          hij
      _ = u.app _ j := by
          simp [u, tauFP, NatTrans.naturality_apply, yonedaEquiv_symm_naturality_left]
  let ℓ : L ⟶ hTeta.rep.pullback u :=
    hTeta.rep.lift' (i ≫ C.fromSpecResidueField c) j hnat
  haveI : Nonempty L := (isSpecOfField_subsingleton hL).2
  let z : hTeta.rep.pullback u := ℓ (Classical.arbitrary L)
  have hfstz : hTeta.rep.fst' u z = c := by
    rw [← Scheme.Hom.comp_apply ℓ (hTeta.rep.fst' u), hTeta.rep.lift'_fst]
    exact Scheme.fromSpecResidueField_apply c (i _)
  have hcondW : hTeta.rep.fst' u ≫ pullback.snd _ _ =
      hTeta.rep.snd u ≫ C.fromSpecResidueField c' ≫ pullback.snd _ _ := by
    have hw : yoneda.map (hTeta.rep.fst' u) ≫ chartT =
        yoneda.map (hTeta.rep.snd u) ≫ u := by
      simpa [hTeta.rep.map_fst' u] using hTeta.rep.w u
    have hu : u ≫ pullback.snd q (yoneda.map Z.hom.hom) =
        yoneda.map (C.fromSpecResidueField c' ≫ pullback.snd _ _) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
        show yonedaEquiv u = (tauFP c').x from Equiv.apply_symm_apply _ _]
      rw [show (tauFP c').x = chartT.app _ (C.fromSpecResidueField c') from rfl]
      show ((chartT ≫ pullback.snd q (yoneda.map Z.hom.hom)).app _)
          (C.fromSpecResidueField c') = C.fromSpecResidueField c' ≫ pullback.snd _ _
      rw [hchartTsnd]
      rfl
    have hw2 : yoneda.map (hTeta.rep.fst' u) ≫ yoneda.map (pullback.snd _ _) =
        yoneda.map (hTeta.rep.snd u) ≫
          yoneda.map (C.fromSpecResidueField c' ≫ pullback.snd _ _) := by
      have h2 := congrArg (· ≫ pullback.snd q (yoneda.map Z.hom.hom)) hw
      simpa [hchartTsnd, hu] using h2
    exact yoneda.map_injective (by simpa only [← yoneda.map_comp] using hw2)
  have hR : B.Contains (hTeta.rep.pullback u) := by
    let m : (hTeta.rep.pullback u) ⟶ pullback (pullback.snd _ _ ≫ Z.hom.hom)
        (C.fromSpecResidueField c' ≫ pullback.snd _ _ ≫ Z.hom.hom) :=
      pullback.lift (hTeta.rep.fst' u) (hTeta.rep.snd u) (by
        calc hTeta.rep.fst' u ≫ (pullback.snd _ _ ≫ Z.hom.hom)
            = (hTeta.rep.fst' u ≫ pullback.snd _ _) ≫ Z.hom.hom :=
              (Category.assoc _ _ _).symm
          _ = (hTeta.rep.snd u ≫ C.fromSpecResidueField c' ≫ pullback.snd _ _) ≫
                Z.hom.hom := by rw [hcondW]
          _ = hTeta.rep.snd u ≫ (C.fromSpecResidueField c' ≫ pullback.snd _ _ ≫
                Z.hom.hom) := by rw [Category.assoc, Category.assoc])
    haveI : Mono m := ⟨fun {T} k k' hk => by
      have e1 : k ≫ hTeta.rep.snd u = k' ≫ hTeta.rep.snd u := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      have e2 : k ≫ hTeta.rep.fst' u = k' ≫ hTeta.rep.fst' u := by
        simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
      exact hTeta.rep.hom_ext' e2 e1⟩
    exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ Z.left.property) (B.residueField_spec_contains (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ Z.left.property) c'))
  let σz : Stacks.AlgebraicGeometry.siteObject B W hW (B.residueField_spec_contains hR z)
        ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
          pullback.snd _ _ ≫ Z.hom.hom) ⟶
      Csite :=
    Over.homMk (ObjectProperty.homMk
        ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u))
      (B.inclusion.map_injective (by
        rw [Functor.map_comp]
        show ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u) ≫
            (pullback.snd _ _ ≫ Z.hom.hom) =
          (hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
            pullback.snd _ _ ≫ Z.hom.hom
        simp only [Category.assoc]))
  let r : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B W hW
      (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) :=
    { carrier := (hTeta.rep.pullback u).residueField z
      contained := B.residueField_spec_contains hR z
      toBase := (hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
        pullback.snd _ _ ≫ Z.hom.hom
      value := chartS.app _ σz }
  obtain ⟨φc, hφc⟩ := Stacks.AlgebraicGeometry.exists_residueFieldHom_comp_fromSpecResidueField
    ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u) c
    (fun y => (Scheme.Hom.comp_apply _ _ y).trans
      ((congrArg (fun w => hTeta.rep.fst' u w) (Scheme.fromSpecResidueField_apply z y)).trans
        hfstz))
  obtain ⟨φc', hφc'⟩ := Stacks.AlgebraicGeometry.exists_residueFieldHom_comp_fromSpecResidueField
    ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.snd u ≫
      C.fromSpecResidueField c') c'
    (fun y => (Scheme.Hom.comp_apply _ _ y).trans
      ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply c' _)))
  let σc : r.siteObject ⟶ (stackFP c).siteObject :=
    Over.homMk (ObjectProperty.homMk (Spec.map φc)) (B.inclusion.map_injective (by
      show Spec.map φc ≫ (stackFP c).toBase = r.toBase
      rw [show (stackFP c).toBase =
          C.fromSpecResidueField c ≫ pullback.snd _ _ ≫ Z.hom.hom from hrepToBase c]
      show Spec.map φc ≫ (C.fromSpecResidueField c ≫ pullback.snd _ _ ≫ Z.hom.hom) =
        (hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
          pullback.snd _ _ ≫ Z.hom.hom
      simp only [← Category.assoc, hφc] <;> exact rfl))
  have hσc'snd : (Spec.map φc' ≫ C.fromSpecResidueField c') ≫ pullback.snd _ _ =
      (hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
        pullback.snd _ _ :=
    (congrArg (· ≫ pullback.snd _ _) hφc').trans
      (((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
        (congrArg _ hcondW.symm))
  let σc' : r.siteObject ⟶ (stackFP c').siteObject :=
    Over.homMk (ObjectProperty.homMk (Spec.map φc')) (B.inclusion.map_injective (by
      show Spec.map φc' ≫ (stackFP c').toBase = r.toBase
      rw [show (stackFP c').toBase =
          C.fromSpecResidueField c' ≫ pullback.snd _ _ ≫ Z.hom.hom from hrepToBase c']
      show Spec.map φc' ≫ (C.fromSpecResidueField c' ≫ pullback.snd _ _ ≫ Z.hom.hom) =
        (hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
          pullback.snd _ _ ≫ Z.hom.hom
      simp only [← Category.assoc, hσc'snd] <;> exact rfl))
  refine (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B W hW _ (stackFP c) (stackFP c')).2
    ⟨r, ⟨σc, ?_⟩, ⟨σc', ?_⟩⟩
  · have hσeq : σc ≫ (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value = σz := by
      apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map_injective
      exact (Functor.map_comp _ _ _).trans ((congrArg _ (hrepMap c)).trans hφc)
    show (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).map
        σc.op (stackFP c).value = r.value
    change (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).map
        σc.op (chartS.app _
          (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value) = r.value
    exact (NatTrans.naturality_apply chartS σc.op _).symm.trans
      (congrArg (chartS.app _) hσeq)
  · apply yonedaEquiv.symm.injective
    have happ := congrFun (congrArg (fun φ => φ.app (op (hTeta.rep.pullback u))) (by
      simpa [hTeta.rep.map_fst' u] using hTeta.rep.w u :
      yoneda.map (hTeta.rep.fst' u) ≫ chartT = yoneda.map (hTeta.rep.snd u) ≫ u))
      (𝟙 (hTeta.rep.pullback u))
    have hchartSymm : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B W hW)
        (y : (yoneda.obj Csite).obj (op T)),
        yonedaEquiv.symm (chartS.app (op T) y) = yoneda.map y ≫ chartS := by
      intro T y
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      exact Equiv.apply_symm_apply _ _
    show yonedaEquiv.symm ((pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW
        (spaceRestriction B W hW F q).toFunctor)).map σc'.op (stackFP c').value) =
      yonedaEquiv.symm r.value
    rw [← yonedaEquiv_symm_naturality_left]
    change yoneda.map σc' ≫ yonedaEquiv.symm (chartS.app
        (op (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').siteObject)
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) =
      yonedaEquiv.symm (chartS.app (op (Stacks.AlgebraicGeometry.siteObject B W hW (B.residueField_spec_contains hR z)
        ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
          pullback.snd _ _ ≫ Z.hom.hom))) σz)
    refine (congrArg (yoneda.map σc' ≫ ·) (hchartSymm _ _)).trans ?_
    rw [hchartSymm, ← Category.assoc]
    apply pullback.hom_ext
    · have hσsite : (σc' ≫ ((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value :
            (stackFP c').siteObject ⟶ Csite)) ≫ projZ =
          σz ≫ projZ := by
        apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map_injective
        exact ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map_comp _ _).trans
          ((congrArg (· ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projZ)
              (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map_comp σc' _).trans
                (congrArg _ (hrepMap c')))).trans
            (hσc'snd.trans (Category.assoc _ _ _).symm))
      calc ((yoneda.map σc' ≫ yoneda.map
              (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) ≫ chartS) ≫
            pullback.fst g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)
          = (yoneda.map (σc' ≫ (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) ≫
              chartS) ≫ pullback.fst g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) :=
            congrArg (· ≫ pullback.fst g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
              (congrArg (· ≫ chartS) (yoneda.map_comp _ _).symm)
        _ = yoneda.map (σc' ≫ (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) ≫
              (chartS ≫ pullback.fst g
                (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) :=
            Category.assoc _ _ _
        _ = yoneda.map (σc' ≫ (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) ≫
              yoneda.map projZ := congrArg _ hchartSfst
        _ = yoneda.map ((σc' ≫ (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) ≫
              projZ) := (yoneda.map_comp _ _).symm
        _ = yoneda.map (σz ≫ projZ) := congrArg yoneda.map hσsite
        _ = yoneda.map σz ≫ yoneda.map projZ := yoneda.map_comp _ _
        _ = (yoneda.map σz ≫ chartS) ≫ pullback.fst g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) := by
            rw [← hchartSfst, Category.assoc]
    ·
      have hcomp1 : ∀ (T : Scheme.{u}) (y : (yoneda.obj C).obj (op T)),
          (pullback.fst q (yoneda.map Z.hom.hom)).app _ (chartT.app _ y) =
            π.a.app _ (y ≫ pullback.fst _ _) :=
        fun T y => by
          show (pullback.fst q (yoneda.map Z.hom.hom)).app _ (chartT.app _ y) =
            π.a.app _ (y ≫ pullback.fst _ _)
          rw [show (pullback.fst q (yoneda.map Z.hom.hom)).app _ (chartT.app _ y) =
              ((chartT ≫ pullback.fst q (yoneda.map Z.hom.hom)).app _ y) from rfl,
            hchartTfst]
          rfl
      have hcomp2 : ∀ (T : Scheme.{u}) (y : (yoneda.obj (Spec (C.residueField c'))).obj (op T)),
          (pullback.fst q (yoneda.map Z.hom.hom)).app _ (u.app _ y) =
            π.a.app _ (y ≫ C.fromSpecResidueField c' ≫ pullback.fst _ _) :=
        fun T y => (congrArg _ (yonedaEquiv_symm_app_apply (tauFP c').x _ y)).trans
          ((NatTrans.naturality_apply _ y.op _).trans
            ((congrArg (F.map y.op) (hcomp1 _ (C.fromSpecResidueField c'))).trans
              (NatTrans.naturality_apply π.a y.op _).symm))
      have happπ : π.a.app (op (hTeta.rep.pullback u))
            (hTeta.rep.fst' u ≫ pullback.fst _ _) =
          π.a.app (op (hTeta.rep.pullback u))
            (hTeta.rep.snd u ≫ C.fromSpecResidueField c' ≫ pullback.fst _ _) :=
        (hcomp1 _ (hTeta.rep.fst' u)).symm.trans
          ((congrArg (fun s => ((pullback.fst q (yoneda.map Z.hom.hom)).app _ s)) happ).trans
            (hcomp2 _ (hTeta.rep.snd u)))
      have n1 : ∀ {S T : Scheme.{u}} (φ : S ⟶ T) (h : T ⟶ π.U),
            π.a.app (op S) (φ ≫ h) = F.map φ.op (π.a.app (op T) h) :=
          fun φ h => NatTrans.naturality_apply π.a φ.op h
      have esch : Spec.map φc' ≫ C.fromSpecResidueField c' ≫
              (pullback.fst _ _ : C ⟶ π.U) =
            (hTeta.rep.pullback u).fromSpecResidueField z ≫
              (hTeta.rep.snd u ≫ C.fromSpecResidueField c' ≫
                (pullback.fst _ _ : C ⟶ π.U)) :=
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (pullback.fst _ _ : C ⟶ π.U)) hφc')).trans
            ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))
      have h2 : π.a.app _ (Spec.map φc' ≫ C.fromSpecResidueField c' ≫ pullback.fst _ _) =
            π.a.app _ ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
              pullback.fst _ _) :=
          (congrArg _ esch).trans ((n1 _ _).trans
            ((congrArg _ happπ.symm).trans (n1 _ _).symm))
      have hcalc : F.map (Spec.map φc' ≫ C.fromSpecResidueField c' ≫ pullback.fst _ _).op
              (yonedaEquiv π.a) =
            F.map ((hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u ≫
              pullback.fst _ _).op (yonedaEquiv π.a) := by
        rw [key, key]
        exact h2
      rw [Category.assoc, Category.assoc, Category.assoc, hchartSsnd]
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, NatTrans.comp_app, types_comp_apply,
          Function.comp_apply, yoneda_map_app]
      apply yonedaEquiv.injective
      apply Subtype.ext
      show F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
            (σc' ≫ (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value ≫ projV)).op x₀.1 =
          F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map (σz ≫ projV)).op x₀.1
      have hm1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map σc' = Spec.map φc' := rfl
      have hm2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map σz =
          (hTeta.rep.pullback u).fromSpecResidueField z ≫ hTeta.rep.fst' u := rfl
      simp only [Functor.map_comp, htoV, hm1, hm2, hx0, ← Category.assoc]
      have esch2 : (Spec.map φc' ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
            (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value) ≫
            pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom =
          (Spec.map φc' ≫ C.fromSpecResidueField c') ≫
            pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom :=
        congrArg (· ≫ pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom)
          (congrArg (Spec.map φc' ≫ ·) (hrepMap c'))
      exact (congrArg (fun φ => F.map φ.op (yonedaEquiv π.a)) esch2).trans
        ((congrArg (fun φ => F.map φ.op (yonedaEquiv π.a))
          (Category.assoc (Spec.map φc') (C.fromSpecResidueField c')
            (pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom))).trans hcalc)
/-- Kernel comparison, StacksFrontier-to-TauCeti direction: a common StacksFrontier
extension of two chart points maps to a common field-valued extension in the TauCeti sense. -/
private theorem kernel_rv (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (W : Scheme.{u}) (hW : B.Contains W)
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj W) (π : EtalePresentation F)
    (hπ : B.Contains π.U) (Z : Stacks.AlgebraicGeometry.BigFppfOver B W hW)
    (g : yoneda.obj Z ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hW)))) :
    let C : Scheme.{u} := pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom
    let Csite : Stacks.AlgebraicGeometry.BigFppfOver B W hW :=
      Stacks.AlgebraicGeometry.siteObject B W hW (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ Z.left.property)
        (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom ≫ Z.hom.hom)
    let Vsite : Stacks.AlgebraicGeometry.BigFppfOver B W hW := Stacks.AlgebraicGeometry.siteObject B W hW hπ (yonedaEquiv (π.a ≫ q))
    ∀ (x₀ : (spaceRestriction B W hW F q).toFunctor.obj (op Vsite))
      (projV : Csite ⟶ Vsite) (projZ : Csite ⟶ Z)
      (chartT : yoneda.obj C ⟶ pullback q (yoneda.map Z.hom.hom))
      (chartS : yoneda.obj Csite ⟶ pullback g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
      (hTeta : MorphismProperty.presheaf (@Etale.{u}) chartT)
      (hchartTfst : chartT ≫ pullback.fst q (yoneda.map Z.hom.hom) =
        yoneda.map (pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom) ≫ π.a)
      (hchartTsnd : chartT ≫ pullback.snd q (yoneda.map Z.hom.hom) =
        yoneda.map (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom))
      (hchartSfst : chartS ≫ pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
        yoneda.map projZ)
      (hchartSsnd : chartS ≫ pullback.snd g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
        yoneda.map projV ≫ yonedaEquiv.symm x₀)
      (htoV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projV =
        pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom)
      (htoZ' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projZ =
        pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom)
      (hrepMap : ∀ c : C, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value =
          C.fromSpecResidueField c)
      (hrepToBase : ∀ c : C, (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).toBase =
        C.fromSpecResidueField c ≫ pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom ≫
          Z.hom.hom)
      (hx0 : x₀.1 = yonedaEquiv (F := F) π.a),
      ∀ c c' : C,
      (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
          ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c =
          (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c' →
        (fun v => Points.map chartT (schemePoint C v)) c =
          (fun v => Points.map chartT (schemePoint C v)) c' := by
  intro C Csite Vsite x₀ projV projZ chartT chartS hTeta hchartTfst hchartTsnd hchartSfst
    hchartSsnd htoV htoZ' hrepMap hrepToBase hx0
  let tauFP : ∀ c : (pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom : Scheme.{u}), FieldPoint (pullback q (yoneda.map Z.hom.hom)) := fun c =>
    ⟨Spec (C.residueField c), ⟨C.residueField c, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      chartT.app _ (C.fromSpecResidueField c)⟩
  have hfT : ∀ c, Points.map chartT (schemePoint C c) = Points.mk (tauFP c) := by
    intro c
    simp [tauFP, schemePoint_eq, Points.map_mk]
  let stackFP : ∀ c : (pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom : Scheme.{u}), Stacks.AlgebraicGeometry.Space.FieldValuedPoint B W hW
      (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) := fun c =>
    Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B W hW _ chartS (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c)
  have hgS : ∀ c, Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c) =
      (stackFP c).class B W hW _ := by
    intro c
    have h1 : (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c =
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).class B W hW (yoneda.obj Csite) := by
      apply (Stacks.AlgebraicGeometry.Space.bijective_pointsToScheme B W hW Csite).injective
      rw [← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Homeomorph.apply_symm_apply,
        Stacks.AlgebraicGeometry.Space.pointsToScheme_class, Stacks.AlgebraicGeometry.Space.schemePointRepresentative_point]
    rw [h1, Stacks.AlgebraicGeometry.Space.pointsMap_class]
  have key : ∀ {T : Scheme.{u}} (f : T ⟶ π.U),
      F.map f.op (yonedaEquiv (F := F) π.a) = π.a.app (op T) f := by
    intro T f
    have h1 : yonedaEquiv (F := F) π.a = π.a.app (op π.U) (𝟙 π.U) := rfl
    simpa [h1] using (NatTrans.naturality_apply π.a f.op (𝟙 π.U)).symm
  intro c c' hStk
  simp only [hgS] at hStk
  simp only [hfT]
  obtain ⟨r, ⟨fc, hfc⟩, ⟨fc', hfc'⟩⟩ :=
    (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B W hW _ (stackFP c) (stackFP c')).1 hStk
  refine (points_mk_eq_iff).2 ⟨Spec (.of r.carrier),
    ⟨CommRingCat.of r.carrier, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc', ?_⟩
  have hsymmT : ∀ (T : Scheme.{u}) (y : (yoneda.obj C).obj (op T)),
      yonedaEquiv.symm (chartT.app _ y) = yoneda.map y ≫ chartT := by
    intro T y
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact Equiv.apply_symm_apply _ _
  have e1 : yonedaEquiv.symm ((pullback q (yoneda.map Z.hom.hom)).map
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc).op (tauFP c).x) =
      yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫ C.fromSpecResidueField c) ≫ chartT :=
    (yonedaEquiv_symm_naturality_left _ _ _).symm.trans
      ((congrArg (yoneda.map _ ≫ ·) (hsymmT _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ chartT) (yoneda.map_comp _ _).symm)))
  have e2 : yonedaEquiv.symm ((pullback q (yoneda.map Z.hom.hom)).map
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc').op (tauFP c').x) =
      yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫ C.fromSpecResidueField c') ≫ chartT :=
    (yonedaEquiv_symm_naturality_left _ _ _).symm.trans
      ((congrArg (yoneda.map _ ≫ ·) (hsymmT _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ chartT) (yoneda.map_comp _ _).symm)))
  apply yonedaEquiv.symm.injective
  refine (e1.trans ?_).trans e2.symm
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    have h1 : F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫
          C.fromSpecResidueField c ≫ pullback.fst _ _).op (yonedaEquiv π.a) =
        ((pullback.snd g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
          r.value).1 := by
      have hin : F.map (C.fromSpecResidueField c ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          ((pullback.snd g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
            (stackFP c).value).1 := by
        show F.map (C.fromSpecResidueField c ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          (((chartS ≫ pullback.snd g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
            (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value)).1
        rw [hchartSsnd]
        simp only [NatTrans.comp_app, types_comp_apply, Function.comp_apply, yoneda_map_app]
        show F.map (C.fromSpecResidueField c ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          ((spaceRestriction B W hW F q).toFunctor.map
            (((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value ≫ projV)).op x₀).1
        show F.map (C.fromSpecResidueField c ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
            ((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value ≫ projV)).op
            x₀.1
        rw [hx0, Functor.map_comp, hrepMap, htoV]
        rfl
      calc F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫
            C.fromSpecResidueField c ≫ pullback.fst _ _).op (yonedaEquiv π.a)
          = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc).op
              (F.map (C.fromSpecResidueField c ≫ pullback.fst _ _).op
                (yonedaEquiv π.a)) := by
            rw [op_comp, Functor.map_comp, types_comp_apply]
            rfl
        _ = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc).op
              (((pullback.snd g
                (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
                (stackFP c).value).1) := congrArg _ hin
        _ = ((pullback.snd g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
              ((pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW
                (spaceRestriction B W hW F q).toFunctor)).map fc.op
                (stackFP c).value)).1 := by
            rw [NatTrans.naturality_apply (pullback.snd g
                (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) fc.op
              (stackFP c).value]
            rfl
        _ = ((pullback.snd g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
              r.value).1 :=
            congrArg (fun s => ((pullback.snd g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW
                (spaceRestriction B W hW F q).toFunctor)).app _ s).1) hfc
    have h2 : F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫
          C.fromSpecResidueField c' ≫ pullback.fst _ _).op (yonedaEquiv π.a) =
        ((pullback.snd g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
          r.value).1 := by
      have hin : F.map (C.fromSpecResidueField c' ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          ((pullback.snd g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
            (stackFP c').value).1 := by
        show F.map (C.fromSpecResidueField c' ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          (((chartS ≫ pullback.snd g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
            (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value)).1
        rw [hchartSsnd]
        simp only [NatTrans.comp_app, types_comp_apply, Function.comp_apply, yoneda_map_app]
        show F.map (C.fromSpecResidueField c' ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          ((spaceRestriction B W hW F q).toFunctor.map
            (((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value ≫ projV)).op x₀).1
        show F.map (C.fromSpecResidueField c' ≫ pullback.fst _ _).op
            (yonedaEquiv π.a) =
          F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
            ((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value ≫ projV)).op
            x₀.1
        rw [hx0, Functor.map_comp, hrepMap, htoV]
        rfl
      calc F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫
            C.fromSpecResidueField c' ≫ pullback.fst _ _).op (yonedaEquiv π.a)
          = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc').op
              (F.map (C.fromSpecResidueField c' ≫ pullback.fst _ _).op
                (yonedaEquiv π.a)) := by
            rw [op_comp, Functor.map_comp, types_comp_apply]
            rfl
        _ = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc').op
              (((pullback.snd g
                (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
                (stackFP c').value).1) := congrArg _ hin
        _ = ((pullback.snd g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
              ((pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW
                (spaceRestriction B W hW F q).toFunctor)).map fc'.op
                (stackFP c').value)).1 := by
            rw [NatTrans.naturality_apply (pullback.snd g
                (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) fc'.op
              (stackFP c').value]
            rfl
        _ = ((pullback.snd g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
              r.value).1 :=
            congrArg (fun s => ((pullback.snd g
              (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW
                (spaceRestriction B W hW F q).toFunctor)).app _ s).1) hfc'
    rw [show ((yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫
          C.fromSpecResidueField c) ≫ chartT) ≫ pullback.fst q (yoneda.map Z.hom.hom)) =
        yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫ C.fromSpecResidueField c ≫
          pullback.fst _ _) ≫ π.a from
      (Category.assoc _ _ _).trans
        ((congrArg (yoneda.map _ ≫ ·) (hchartTfst)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ π.a) (yoneda.map_comp _ _).symm).trans
              (congrArg (· ≫ π.a) (congrArg yoneda.map (Category.assoc _ _ _)))))),
      show ((yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫
          C.fromSpecResidueField c') ≫ chartT) ≫ pullback.fst q (yoneda.map Z.hom.hom)) =
        yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫ C.fromSpecResidueField c' ≫
          pullback.fst _ _) ≫ π.a from
      (Category.assoc _ _ _).trans
        ((congrArg (yoneda.map _ ≫ ·) (hchartTfst)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ π.a) (yoneda.map_comp _ _).symm).trans
              (congrArg (· ≫ π.a) (congrArg yoneda.map (Category.assoc _ _ _))))))]
    simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, NatTrans.naturality_apply]
    simpa only [← key, op_comp, Functor.map_comp, types_comp_apply, Category.assoc,
      yonedaEquiv_comp]
      using h1.trans h2.symm
  ·
    have h1 := congrArg (fun s => ((pullback.fst g
      (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _ s)) hfc
    have h2 := congrArg (fun s => ((pullback.fst g
      (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _ s)) hfc'
    simp [hchartSfst, stackFP, hrepMap, htoZ', Subfunctor.toFunctor_map, ← NatTrans.comp_app, yoneda_map_app] at h1 h2
    have hBc : (Over.Hom.left ((pullback.fst g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
        (stackFP c).value)).hom =
        C.fromSpecResidueField c ≫ pullback.snd _ _ := by
      rw [show ((pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
          (stackFP c).value) =
          (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value ≫ projZ from by
        show (((chartS ≫ pullback.fst g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
            (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value)) = _
        rw [hchartSfst, yoneda_map_app]
        rfl]
      show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
          ((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value ≫ projZ) = _
      rw [Functor.map_comp, hrepMap, htoZ']
      rfl
    have hBc' : (Over.Hom.left ((pullback.fst g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
        (stackFP c').value)).hom =
        C.fromSpecResidueField c' ≫ pullback.snd _ _ := by
      rw [show ((pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
          (stackFP c').value) =
          (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value ≫ projZ from by
        show (((chartS ≫ pullback.fst g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
            (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value)) = _
        rw [hchartSfst, yoneda_map_app]
        rfl]
      show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
          ((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c').value ≫ projZ) = _
      rw [Functor.map_comp, hrepMap, htoZ']
      rfl
    rw [show ((yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫
          C.fromSpecResidueField c) ≫ chartT) ≫ pullback.snd q (yoneda.map Z.hom.hom)) =
        yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc ≫ C.fromSpecResidueField c ≫
          pullback.snd _ _) from
      (Category.assoc _ _ _).trans
        ((congrArg (yoneda.map _ ≫ ·) (hchartTsnd)).trans
          ((yoneda.map_comp _ _).symm.trans
            (congrArg yoneda.map (Category.assoc _ _ _)))),
      show ((yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫
          C.fromSpecResidueField c') ≫ chartT) ≫ pullback.snd q (yoneda.map Z.hom.hom)) =
        yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map fc' ≫ C.fromSpecResidueField c' ≫
          pullback.snd _ _) from
      (Category.assoc _ _ _).trans
        ((congrArg (yoneda.map _ ≫ ·) (hchartTsnd)).trans
          ((yoneda.map_comp _ _).symm.trans
            (congrArg yoneda.map (Category.assoc _ _ _))))]
    convert congrArg yoneda.map (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map (h1.trans h2.symm)) using 1 <;>
      (try simp [hchartSfst, stackFP, hrepMap, htoZ', Functor.map_comp, yoneda_map_app,
        ← NatTrans.comp_app]) <;> congr 1 <;> congr 1 <;>
      (show _ = (Over.Hom.left ((chartS ≫ pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)).app _
          (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite _).value)).hom) <;>
      rw [hchartSfst, yoneda_map_app] <;>
      (show _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
        ((Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite _).value ≫ projZ)) <;>
      (rw [Functor.map_comp, hrepMap, htoZ']) <;> rfl

/-- The StacksFrontier point space of the base change of the restriction of `F` to the big
fppf site of `W` along `g : h_Z ⟶ h_W` is homeomorphic to the TauCeti point space of the fibre
product of presheaves `F ×_{h_W} h_Z`; the points of `h_Z` in the two readings are
homeomorphic, and the homeomorphisms intertwine the two projections to the points of `Z`. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_closed_base_change.homeomorph"]
theorem exists_homeomorph_spaceRestriction_baseChange (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (W : Scheme.{u})
    (hW : B.Contains W) (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj W) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (Z : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (g : yoneda.obj Z ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hW)))) :
    ∃ (φ : @Homeomorph (Stacks.AlgebraicGeometry.Space.points B W hW
          (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)))
        (Points (pullback q (yoneda.map Z.hom.hom)))
        (Stacks.AlgebraicGeometry.Space.pointTopology B W hW
          (pullback g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)))
        inferInstance)
      (ψ : @Homeomorph (Stacks.AlgebraicGeometry.Space.points B W hW (yoneda.obj Z))
        (Points (yoneda.obj Z.left.obj))
        (Stacks.AlgebraicGeometry.Space.pointTopology B W hW (yoneda.obj Z)) inferInstance),
      ∀ p, ψ (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) p) =
        Points.map (pullback.snd q (yoneda.map Z.hom.hom)) (φ p) := by
  let Vsite : Stacks.AlgebraicGeometry.BigFppfOver B W hW := Stacks.AlgebraicGeometry.siteObject B W hW hπ (yonedaEquiv (π.a ≫ q))
  let x₀ : (spaceRestriction B W hW F q).toFunctor.obj (op Vsite) :=
    ⟨(yonedaEquiv (F := F) π.a : F.obj (op π.U)),
      (mem_spaceRestriction_iff B W hW F q (op Vsite) _).2 rfl⟩
  have key : ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso],
      MorphismProperty.presheaf P π.a →
      MorphismProperty.presheaf (P.inverseImage (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW))
        (yonedaEquiv.symm x₀) := chart_key π hπ
  let C : Scheme.{u} := pullback (yonedaEquiv (π.a ≫ q)) Z.hom.hom
  have hC : B.Contains C := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ Z.left.property
  let Csite : Stacks.AlgebraicGeometry.BigFppfOver B W hW :=
    Stacks.AlgebraicGeometry.siteObject B W hW hC (pullback.snd _ _ ≫ Z.hom.hom)
  let projV : Csite ⟶ Vsite := Over.homMk (ObjectProperty.homMk (pullback.fst _ _))
    (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      show pullback.fst _ _ ≫ yonedaEquiv (π.a ≫ q) = pullback.snd _ _ ≫ Z.hom.hom
      exact pullback.condition))
  let projZ : Csite ⟶ Z := Over.homMk (ObjectProperty.homMk (pullback.snd _ _))
    (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      show pullback.snd _ _ ≫ Z.hom.hom = pullback.snd _ _ ≫ Z.hom.hom
      rfl))
  have hg : g = yoneda.map (Over.mkIdTerminal.from Z) := by
    have h1 : yoneda.preimage g = Over.mkIdTerminal.from Z :=
      Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _
    rw [← h1, yoneda.map_preimage]
  have hπq : π.a ≫ q = yoneda.map (yonedaEquiv (π.a ≫ q)) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  let chartT : yoneda.obj C ⟶ pullback q (yoneda.map Z.hom.hom) :=
    pullback.lift (yoneda.map (pullback.fst _ _) ≫ π.a) (yoneda.map (pullback.snd _ _)) (by
      calc (yoneda.map (pullback.fst _ _) ≫ π.a) ≫ q
          = yoneda.map (pullback.fst _ _) ≫ (π.a ≫ q) := Category.assoc _ _ _
        _ = yoneda.map (pullback.fst _ _) ≫ yoneda.map (yonedaEquiv (π.a ≫ q)) :=
            congrArg _ hπq
        _ = yoneda.map (pullback.fst _ _ ≫ yonedaEquiv (π.a ≫ q)) :=
            (yoneda.map_comp _ _).symm
        _ = yoneda.map (pullback.snd _ _ ≫ Z.hom.hom) := by rw [pullback.condition]
        _ = yoneda.map (pullback.snd _ _) ≫ yoneda.map Z.hom.hom := yoneda.map_comp _ _)
  let chartS : yoneda.obj Csite ⟶ pullback g
      (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) :=
    pullback.lift (yoneda.map projZ) (yoneda.map projV ≫ yonedaEquiv.symm x₀) (by
      exact ((Over.mkIdTerminal (X := B.obj hW)).isTerminalObj yoneda _).hom_ext _ _)
  haveI : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  haveI : (MorphismProperty.presheaf (@Surjective.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  haveI : (MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Etale.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  haveI : (MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Surjective.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  let sqC : IsPullback (yoneda.map (pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom))
      (yoneda.map (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom))
      (yoneda.map (yonedaEquiv (π.a ≫ q))) (yoneda.map Z.hom.hom) :=
    (IsPullback.of_hasPullback _ _).map yoneda
  let eT : yoneda.obj C ≅ pullback (pullback.fst q (yoneda.map Z.hom.hom)) π.a :=
    { hom := pullback.lift chartT (yoneda.map (pullback.fst _ _)) (by simp [chartT])
      inv := (pullback.lift (pullback.snd _ _)
          (pullback.fst _ _ ≫ pullback.snd q (yoneda.map Z.hom.hom)) (by
            calc pullback.snd _ _ ≫ yoneda.map (yonedaEquiv (π.a ≫ q))
                = pullback.snd _ _ ≫ (π.a ≫ q) := congrArg _ hπq.symm
              _ = (pullback.snd _ _ ≫ π.a) ≫ q := (Category.assoc _ _ _).symm
              _ = (pullback.fst _ _ ≫ pullback.fst q (yoneda.map Z.hom.hom)) ≫ q := by
                  rw [pullback.condition]
              _ = pullback.fst _ _ ≫ pullback.snd q (yoneda.map Z.hom.hom) ≫
                    yoneda.map Z.hom.hom := by
                  rw [Category.assoc, pullback.condition])) ≫ sqC.isoPullback.inv
      hom_inv_id := by
        apply sqC.hom_ext <;>
          simp [chartT, sqC.isoPullback_inv_fst, sqC.isoPullback_inv_snd, yonedaEquiv_yoneda_map] <;>
          try rw [yonedaEquiv_yoneda_map]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext <;>
            simp [chartT, sqC.isoPullback_inv_fst, sqC.isoPullback_inv_snd, pullback.condition,
              yonedaEquiv_yoneda_map]
        · simp [chartT, sqC.isoPullback_inv_fst, sqC.isoPullback_inv_snd, pullback.condition,
            yonedaEquiv_yoneda_map] }
  have htoV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projV = pullback.fst _ _ := rfl
  have htoZ' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map projZ = pullback.snd _ _ := rfl
  have htoFromZ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map (Over.mkIdTerminal.from Z) = Z.hom.hom := by
    have h : (Over.mkIdTerminal.from Z).left ≫ 𝟙 _ = Z.hom := Over.w _
    rw [Category.comp_id] at h
    exact congrArg (fun f => f.hom) h
  have htoFromV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map (Over.mkIdTerminal.from Vsite) =
      yonedaEquiv (π.a ≫ q) := by
    have h : (Over.mkIdTerminal.from Vsite).left ≫ 𝟙 _ = Vsite.hom := Over.w _
    rw [Category.comp_id] at h
    exact congrArg (fun f => f.hom) h
  let sqSite : IsPullback projZ projV (Over.mkIdTerminal.from Z)
      (Over.mkIdTerminal.from Vsite) :=
    IsPullback.of_map_of_faithful (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW) (by
      rw [htoZ', htoV, htoFromZ, htoFromV]
      exact (IsPullback.of_hasPullback _ _).flip)
  let eS : yoneda.obj Csite ≅ pullback
      (pullback.snd g (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
      (yonedaEquiv.symm x₀) :=
    { hom := pullback.lift chartS (yoneda.map projV) (by simp [chartS])
      inv := (pullback.lift (pullback.fst _ _ ≫ pullback.fst g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
          (pullback.snd _ _) (by
            exact ((Over.mkIdTerminal (X := B.obj hW)).isTerminalObj yoneda _).hom_ext _ _)) ≫
        (sqSite.map yoneda).isoPullback.inv
      hom_inv_id := by
        apply (sqSite.map yoneda).hom_ext <;>
          simp [hg, chartS, (sqSite.map yoneda).isoPullback_inv_fst,
            (sqSite.map yoneda).isoPullback_inv_snd]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext <;>
            simp [hg, chartS, (sqSite.map yoneda).isoPullback_inv_fst,
              (sqSite.map yoneda).isoPullback_inv_snd, pullback.condition]
        · simp [hg, chartS, (sqSite.map yoneda).isoPullback_inv_fst,
            (sqSite.map yoneda).isoPullback_inv_snd] }
  haveI : IsIso eT.hom := eT.isIso_hom
  haveI : IsIso eS.hom := eS.isIso_hom
  have hTeta : MorphismProperty.presheaf (@Etale.{u}) chartT := by
    have hf0 : MorphismProperty.presheaf (@Etale.{u})
        (pullback.fst (pullback.fst q (yoneda.map Z.hom.hom)) π.a) :=
      MorphismProperty.pullback_fst _ _ π.isEtaleAtlas.etale
    have heq : chartT = eT.hom ≫ pullback.fst (pullback.fst q (yoneda.map Z.hom.hom)) π.a :=
      (pullback.lift_fst chartT (yoneda.map (pullback.fst _ _)) _).symm
    rw [heq]
    exact MorphismProperty.RespectsLeft.precomp (Q := MorphismProperty.isomorphisms _)
      eT.hom (MorphismProperty.isomorphisms.infer_property eT.hom) _ hf0
  have hTsurj : MorphismProperty.presheaf (@Surjective.{u}) chartT := by
    have hf0 : MorphismProperty.presheaf (@Surjective.{u})
        (pullback.fst (pullback.fst q (yoneda.map Z.hom.hom)) π.a) :=
      MorphismProperty.pullback_fst _ _ π.isEtaleAtlas.surjective
    have heq : chartT = eT.hom ≫ pullback.fst (pullback.fst q (yoneda.map Z.hom.hom)) π.a :=
      (pullback.lift_fst chartT (yoneda.map (pullback.fst _ _)) _).symm
    rw [heq]
    exact MorphismProperty.RespectsLeft.precomp (Q := MorphismProperty.isomorphisms _)
      eT.hom (MorphismProperty.isomorphisms.infer_property eT.hom) _ hf0
  have hSeta : MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Etale.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW)) chartS := by
    have hf0 : MorphismProperty.presheaf
        (MorphismProperty.inverseImage (@Etale.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW))
        (pullback.fst (pullback.snd g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
          (yonedaEquiv.symm x₀)) :=
      MorphismProperty.pullback_fst _ _ (key _ π.isEtaleAtlas.etale)
    have heq : chartS = eS.hom ≫ pullback.fst (pullback.snd g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
        (yonedaEquiv.symm x₀) := by
      apply pullback.hom_ext <;> simp [eS, chartS]
    rw [heq]
    exact MorphismProperty.RespectsLeft.precomp (Q := MorphismProperty.isomorphisms _)
      eS.hom (MorphismProperty.isomorphisms.infer_property eS.hom) _ hf0
  have hSsurj : MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Surjective.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW)) chartS := by
    have hf0 : MorphismProperty.presheaf
        (MorphismProperty.inverseImage (@Surjective.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW))
        (pullback.fst (pullback.snd g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
          (yonedaEquiv.symm x₀)) :=
      MorphismProperty.pullback_fst _ _ (key _ π.isEtaleAtlas.surjective)
    have heq : chartS = eS.hom ≫ pullback.fst (pullback.snd g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
        (yonedaEquiv.symm x₀) := by
      apply pullback.hom_ext <;> simp [eS, chartS]
    rw [heq]
    exact MorphismProperty.RespectsLeft.precomp (Q := MorphismProperty.isomorphisms _)
      eS.hom (MorphismProperty.isomorphisms.infer_property eS.hom) _ hf0
  have hrepS : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (a : yoneda.obj T ⟶ pullback g
        (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)),
      ∃ (R : Stacks.AlgebraicGeometry.BigFppfOver B W hW) (toC : R ⟶ Csite) (toT : R ⟶ T),
        IsPullback (yoneda.map toC) (yoneda.map toT) chartS a ∧
        Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map toT) := by
    intro T a
    refine ⟨hSeta.rep.pullback a, yoneda.preimage (hSeta.rep.fst a), hSeta.rep.snd a, ?_,
      hSeta.property_snd a⟩
    rw [yoneda.map_preimage]
    exact hSeta.rep.isPullback a
  have hTsurjPts : Function.Surjective (Points.map chartT) := by
    intro p
    induction p using Points.ind with
    | mk a =>
      haveI : Nonempty a.S := (isSpecOfField_subsingleton a.isSpecOfField).2
      let u : yoneda.obj a.S ⟶ pullback q (yoneda.map Z.hom.hom) := yonedaEquiv.symm a.x
      obtain ⟨z, hz⟩ := (hTsurj.property_snd u).surj (Classical.arbitrary a.S)
      refine ⟨Points.map (yoneda.map (hTsurj.rep.fst' u)) (schemePoint (hTsurj.rep.pullback u) z), ?_⟩
      have hw : yoneda.map (hTsurj.rep.fst' u) ≫ chartT = yoneda.map (hTsurj.rep.snd u) ≫ u := by
        simpa [hTsurj.rep.map_fst' u] using hTsurj.rep.w u
      calc Points.map chartT (Points.map (yoneda.map (hTsurj.rep.fst' u))
            (schemePoint (hTsurj.rep.pullback u) z))
          = Points.map (yoneda.map (hTsurj.rep.fst' u) ≫ chartT)
              (schemePoint (hTsurj.rep.pullback u) z) := (pointsMap_comp _ _ _).symm
        _ = Points.map (yoneda.map (hTsurj.rep.snd u) ≫ u)
              (schemePoint (hTsurj.rep.pullback u) z) := by rw [hw]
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
  have hSsurjPts : Function.Surjective (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS) :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B W hW chartS hSsurj
  have hrepMap : ∀ c : C, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W hW).map
        (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).value = C.fromSpecResidueField c := by
    intro c
    exact B.inclusion.map_preimage _
  have hrepToBase : ∀ c : C, (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).toBase =
      C.fromSpecResidueField c ≫ pullback.snd _ _ ≫ Z.hom.hom := by
    intro c
    have h0 : (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B W hW Csite c).toBase =
        B.inclusion.map (B.inclusion.preimage (X := B.obj (B.residueField_spec_contains hC c))
          (Y := Csite.left) (C.fromSpecResidueField c) ≫ Csite.hom) := rfl
    rw [h0, Functor.map_comp, B.inclusion.map_preimage]
    rfl
  have hx0 : x₀.1 = yonedaEquiv (F := F) π.a := rfl
  have hchartTfst : chartT ≫ pullback.fst q (yoneda.map Z.hom.hom) =
      yoneda.map (pullback.fst (yonedaEquiv (π.a ≫ q)) Z.hom.hom) ≫ π.a :=
    pullback.lift_fst _ _ _
  have hchartTsnd : chartT ≫ pullback.snd q (yoneda.map Z.hom.hom) =
      yoneda.map (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom) :=
    pullback.lift_snd _ _ _
  have hchartSfst : chartS ≫ pullback.fst g
      (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
      yoneda.map projZ := pullback.lift_fst _ _ _
  have hchartSsnd : chartS ≫ pullback.snd g
      (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
      yoneda.map projV ≫ yonedaEquiv.symm x₀ := pullback.lift_snd _ _ _
  have hker : ∀ c c' : C,
      (fun v => Points.map chartT (schemePoint C v)) c =
          (fun v => Points.map chartT (schemePoint C v)) c' ↔
        (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
          ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c =
          (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c' :=
    fun c c' => ⟨kernel_fw B W hW F q π hπ Z g x₀ chartT chartS
      hTeta hchartTfst hchartTsnd hchartSfst hchartSsnd htoV htoZ' hrepMap hrepToBase hx0 c c',
    kernel_rv B W hW F q π hπ Z g x₀ projV projZ chartT chartS
      hTeta hchartTfst hchartTsnd hchartSfst hchartSsnd htoV htoZ' hrepMap hrepToBase hx0 c c'⟩
  obtain ⟨eCT, heCT⟩ := schemePoint_homeomorph C
  obtain ⟨eZT, heZT⟩ := schemePoint_homeomorph Z.left.obj
  have hfTcont : Continuous (fun v => Points.map chartT (schemePoint C v)) :=
    (pointsMap_continuous chartT).comp (by
      rw [show schemePoint C = eCT from funext fun s => (heCT s).symm]
      exact eCT.continuous)
  have hfTopen : IsOpenMap (fun v => Points.map chartT (schemePoint C v)) :=
    isOpenMap_pointsMap_of_presheaf_etale chartT hTeta
  have hfTsurj : Function.Surjective (fun v => Points.map chartT (schemePoint C v)) := by
    intro p
    obtain ⟨q, hq⟩ := hTsurjPts p
    obtain ⟨c, hc⟩ := eCT.surjective q
    exact ⟨c, by
      show Points.map chartT (schemePoint C c) = p
      rw [← heCT c, hc, hq]⟩
  have hgScont : Continuous (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) :=
    (Stacks.AlgebraicGeometry.Space.continuous_pointsMap B W hW chartS).comp
      (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm.continuous
  have hgSopen : IsOpenMap (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) :=
    isOpenMap_pointsMap_of_isPullback_etale chartS hrepS
  have hgSsurj : Function.Surjective (fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) :=
    hSsurjPts.comp (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm.surjective
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_factors hfTcont hfTopen hfTsurj hgScont hgSopen hgSsurj
    hker
  refine ⟨φ.symm, (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Z).trans eZT, ?_⟩
  intro p
  obtain ⟨c, rfl⟩ := hgSsurj p
  have hψ : ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Z).trans eZT)
        (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
          (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c))) =
      schemePoint Z.left.obj (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom c) := by
    show eZT ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Z)
        (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
          (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c)))) = _
    rw [heZT, Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply]
    show schemePoint Z.left.obj (Stacks.AlgebraicGeometry.Space.pointsToScheme B W hW Z
        ((Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
            (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor)) ∘
          Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS)
          ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c))) = _
    rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp,
      show chartS ≫ pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor) =
        yoneda.map projZ from pullback.lift_fst _ _ _,
      Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap, htoZ', ← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply,
      Homeomorph.apply_symm_apply]
  calc ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Z).trans eZT)
        (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ (pullback.fst g
          (Stacks.AlgebraicGeometry.Space.toYonedaId B W hW (spaceRestriction B W hW F q).toFunctor))
          (Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm c)))
      = schemePoint Z.left.obj (pullback.snd (yonedaEquiv (π.a ≫ q)) Z.hom.hom c) := hψ
    _ = Points.map (pullback.snd q (yoneda.map Z.hom.hom))
          (Points.map chartT (schemePoint C c)) := by
        rw [← pointsMap_comp,
          show chartT ≫ pullback.snd q (yoneda.map Z.hom.hom) =
            yoneda.map (pullback.snd _ _) from pullback.lift_snd _ _ _, schemePoint_map]
    _ = Points.map (pullback.snd q (yoneda.map Z.hom.hom))
          (φ.symm ((fun v => Stacks.AlgebraicGeometry.Space.pointsMap B W hW _ chartS
            ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B W hW Csite).symm v)) c)) :=
        congrArg _ ((Homeomorph.symm_apply_eq φ).2 (hφ c).symm).symm

end HodgeAtoms.Stack.StacksBridge
