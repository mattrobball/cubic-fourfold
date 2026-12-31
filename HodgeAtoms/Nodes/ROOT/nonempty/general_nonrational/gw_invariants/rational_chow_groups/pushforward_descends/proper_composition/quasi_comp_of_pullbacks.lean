module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

private theorem compact_points_pullback_of_finite_cover
    {X Y P : SchemePresheaf.{u}} {f : X ⟶ Y} {r : P ⟶ Y}
    {I : Type v} (S : I → Scheme.{u})
    (a : ∀ i, yoneda.obj (S i) ⟶ P) (cover : Finset I)
    (hS : ∀ i, IsAffine (S i))
    (hcover : (Set.univ : Set (Points P)) ⊆
      ⋃ i ∈ cover, Set.range (fun x : S i =>
        Points.map (a i) (schemePoint (S i) x)))
    (hcharts : ∀ i, ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X)
      (q : W ⟶ yoneda.obj (S i)),
      IsPullback k q f (a i ≫ r) ∧ IsQuasiCompactHom q) :
    CompactSpace (Points (pullback f r)) := by
  classical
  let qX := pullback.fst f r
  let qP := pullback.snd f r
  have hcharts' := hcharts
  choose Wi ki qi hpb hqi using hcharts'
  let wiToQ (i : I) : Wi i ⟶ pullback f r :=
    pullback.lift (ki i) (qi i ≫ a i) (by
      calc
        ki i ≫ f = qi i ≫ (a i ≫ r) := (hpb i).w
        _ = qi i ≫ a i ≫ r := by simp [Category.assoc])
  have hwiFst (i : I) : wiToQ i ≫ qX = ki i := pullback.lift_fst _ _ _
  have hwiSnd (i : I) : wiToQ i ≫ qP = qi i ≫ a i := pullback.lift_snd _ _ _
  let qSq : CommSq qX qP f r := ⟨pullback.condition⟩
  have hQpb : IsPullback qX qP f r :=
    IsPullback.of_isLimit' qSq (pullbackIsPullback f r)
  have hcoverQ : (Set.univ : Set (Points (pullback f r))) ⊆
      ⋃ i ∈ cover, Set.range (Points.map (wiToQ i)) := by
    intro x _
    induction x using Points.ind with
    | mk a0 =>
      have hmem := hcover (Set.mem_univ (Points.map qP (Points.mk a0)))
      rcases Set.mem_iUnion.mp hmem with ⟨i, hmem⟩
      rcases Set.mem_iUnion.mp hmem with ⟨hi, hmem⟩
      rcases hmem with ⟨u, hu⟩
      have hPpt : Points.map qP (Points.mk a0) =
          Points.map (a i) (schemePoint (S i) u) := hu.symm
      let b : FieldPoint (yoneda.obj (S i)) :=
        ⟨Spec ((S i).residueField u),
          ⟨(S i).residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (S i).fromSpecResidueField u⟩
      have hPpt' : Points.map qP (Points.mk a0) = Points.map (a i) (Points.mk b) := by
        simpa only [schemePoint] using hPpt
      obtain ⟨L, hL, iL, jL, eP⟩ := (points_mk_eq_iff).1
        (by simpa only [Points.map_mk] using hPpt')
      have hcompatS :
          f.app (op a0.S) (qX.app (op a0.S) a0.x) =
            r.app (op a0.S) (qP.app (op a0.S) a0.x) := by
        have hh := ConcreteCategory.congr_hom
          (NatTrans.congr_app hQpb.w (op a0.S)) a0.x
        simpa using hh
      have hcompatL :
          f.app (op L) (X.map iL.op (qX.app (op a0.S) a0.x)) =
            (a i ≫ r).app (op L) ((yoneda.obj (S i)).map jL.op b.x) := by
        calc
          _ = Y.map iL.op (f.app (op a0.S) (qX.app (op a0.S) a0.x)) := by
            simpa using (f.naturality_apply iL.op (qX.app (op a0.S) a0.x))
          _ = Y.map iL.op (r.app (op a0.S) (qP.app (op a0.S) a0.x)) :=
            congrArg (Y.map iL.op) hcompatS
          _ = r.app (op L) (P.map iL.op (qP.app (op a0.S) a0.x)) :=
            (r.naturality_apply iL.op (qP.app (op a0.S) a0.x)).symm
          _ = r.app (op L) (P.map jL.op ((a i).app (op b.S) b.x)) := by rw [eP]
          _ = (a i ≫ r).app (op L) ((yoneda.obj (S i)).map jL.op b.x) := by
            rw [← (a i).naturality_apply jL.op b.x]
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      obtain ⟨w, hwX, hwU⟩ :=
        ((Types.isPullback_iff _ _ _ _).1 ((hpb i).app (op L))).2.2
          (X.map iL.op (qX.app (op a0.S) a0.x))
          ((yoneda.obj (S i)).map jL.op b.x) hcompatL
      have hfst : (qX.app (op L)) ((wiToQ i).app (op L) w) =
          qX.app (op L) ((pullback f r).map iL.op a0.x) := by
        calc
          _ = (ki i).app (op L) w := by
            have hh := ConcreteCategory.congr_hom
              (NatTrans.congr_app (hwiFst i) (op L)) w
            simpa using hh
          _ = X.map iL.op (qX.app (op a0.S) a0.x) := hwX
          _ = qX.app (op L) ((pullback f r).map iL.op a0.x) :=
            (qX.naturality_apply iL.op a0.x).symm
      have hsnd : (qP.app (op L)) ((wiToQ i).app (op L) w) =
          qP.app (op L) ((pullback f r).map iL.op a0.x) := by
        calc
          _ = (qi i ≫ a i).app (op L) w := by
            have hh := ConcreteCategory.congr_hom
              (NatTrans.congr_app (hwiSnd i) (op L)) w
            simpa using hh
          _ = (a i).app (op L) ((qi i).app (op L) w) := rfl
          _ = (a i).app (op L) ((yoneda.obj (S i)).map jL.op b.x) :=
            congrArg ((a i).app (op L)) hwU
          _ = P.map jL.op ((a i).app (op b.S) b.x) := by
            exact (a i).naturality_apply jL.op b.x
          _ = P.map iL.op (qP.app (op a0.S) a0.x) := eP.symm
          _ = qP.app (op L) ((pullback f r).map iL.op a0.x) :=
            (qP.naturality_apply iL.op a0.x).symm
      have hval : (pullback f r).map iL.op a0.x = (wiToQ i).app (op L) w := by
        have hh := ((Types.isPullback_iff _ _ _ _).1 (hQpb.app (op L))).2.1
          ((wiToQ i).app (op L) w) ((pullback f r).map iL.op a0.x) ⟨hfst, hsnd⟩
        exact hh.symm
      have hpoint : Points.map (wiToQ i) (Points.mk ⟨L, hL, w⟩) = Points.mk a0 := by
        rw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, iL, ?_⟩
        change (pullback f r).map (𝟙 L).op ((wiToQ i).app (op L) w) =
          (pullback f r).map iL.op a0.x
        simpa using hval.symm
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ⟨Points.mk ⟨L, hL, w⟩, hpoint⟩⟩⟩
  have compact_of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G)
      (hG : CompactSpace (Points G)) : CompactSpace (Points F) := by
    have ePts : Points F ≃ₜ Points G := by
      refine Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv, ?_, ?_⟩
        (HodgeAtoms.Stack.pointsMap_continuous e.hom)
        (HodgeAtoms.Stack.pointsMap_continuous e.inv)
      · intro x
        rw [← pointsMap_comp, e.hom_inv_id, pointsMap_id]
      · intro x
        rw [← pointsMap_comp, e.inv_hom_id, pointsMap_id]
    letI : CompactSpace (Points G) := hG
    exact Homeomorph.compactSpace ePts.symm
  have compact_of_qc {W : SchemePresheaf.{u}} {S0 : Scheme.{u}}
      (q : W ⟶ yoneda.obj S0) (hq : IsQuasiCompactHom q) (hS0 : IsAffine S0) :
      CompactSpace (Points W) := by
    have hPB : CompactSpace (Points (pullback q (yoneda.map (𝟙 S0)))) :=
      hq S0 hS0 (𝟙 S0)
    have hsq : IsPullback (𝟙 W) q q (𝟙 (yoneda.obj S0)) := IsPullback.of_id_fst
    have e : W ≅ pullback q (yoneda.map (𝟙 S0)) := by
      simpa using hsq.isoPullback
    exact compact_of_iso e hPB
  have hcompactWi (i : I) : CompactSpace (Points (Wi i)) :=
    compact_of_qc (qi i) (hqi i) (hS i)
  have hcompactImage (i : I) : IsCompact (Set.range (Points.map (wiToQ i))) := by
    letI : CompactSpace (Points (Wi i)) := hcompactWi i
    exact isCompact_range (HodgeAtoms.Stack.pointsMap_continuous (wiToQ i))
  have hfiniteCoverCompact : IsCompact
      (⋃ i ∈ cover, Set.range (Points.map (wiToQ i))) := by
    clear hcoverQ hcover
    induction cover using Finset.induction_on with
    | empty => simp
    | @insert i cover hi ih =>
      simpa [hi] using (hcompactImage i).union ih
  have hcoverEq : (Set.univ : Set (Points (pullback f r))) =
      ⋃ i ∈ cover, Set.range (Points.map (wiToQ i)) := by
    apply Set.Subset.antisymm
    · exact hcoverQ
    · intro x hx
      exact Set.mem_univ x
  refine ⟨?_⟩
  simpa [hcoverEq] using hfiniteCoverCompact

/-- If every pullback of `φ` along a morphism from a scheme has quasi-compact projection to that
scheme, then quasi-compactness of `r` implies quasi-compactness of the composite. -/
@[blueprint "quasi_comp_of_pullbacks"]
theorem isQuasiCompactHom_comp_of_pullbacks {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (φ : X ⟶ Y) (r : Y ⟶ yoneda.obj T) (hX : IsAlgebraicSpace X)
    (hY : IsAlgebraicSpace Y) (hr : IsQuasiCompactHom r)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X) (q : W ⟶ yoneda.obj Z),
        IsPullback k q φ z ∧ IsQuasiCompactHom q) :
    IsQuasiCompactHom (φ ≫ r) := by
  have htarget :
      ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T),
        CompactSpace (Points (pullback (φ ≫ r) (yoneda.map s))) := by
    intro V hV s
    let P := pullback r (yoneda.map s)
    have hP : IsAlgebraicSpace P := by
      exact isAlgebraicSpace_pullback r (yoneda.map s) hY
        (IsAlgebraicSpace.yoneda_obj V) (IsAlgebraicSpace.yoneda_obj T)
    have hPcompact : CompactSpace (Points P) := by
      exact hr V hV s
    let PAlg : AlgSpace.{u} := ⟨P, hP⟩
    obtain ⟨U, p, hpEt, hpSurj⟩ := algebraicSpace_hasEtaleAtlas PAlg
    have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
      refine ⟨hpEt.1, hpEt.2.1, ?_⟩
      intro Z z
      obtain ⟨R, hR⟩ := hpEt.2.2 Z z
      obtain ⟨π, hπ⟩ := hR
      refine ⟨R, π, ?_⟩
      letI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact inferInstance
    let A : SmoothAtlas (ofAlgSpace PAlg).toSchPseudofunctor :=
      ⟨U, p, hpSmooth, hpSurj⟩
    have hAtlasMap := points_atlas_and_space_agreement.2 A
    obtain ⟨e⟩ := points_atlas_and_space_agreement.1 PAlg
    letI : CompactSpace (Points P) := hPcompact
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace PAlg)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace PAlg)
    have hStackPointsCompact :
        CompactSpace (dmFiniteTypeProperStacks.points (ofAlgSpace PAlg)) :=
      Homeomorph.compactSpace e
    let f : U → dmFiniteTypeProperStacks.points (ofAlgSpace PAlg) :=
      dmFiniteTypeProperStacks.pointOfScheme (ofAlgSpace PAlg) U p
    have hfOpen : IsOpenMap f := hAtlasMap.2.1
    have hfSurj : Function.Surjective f := hAtlasMap.2.2
    have hcover : (Set.univ : Set (dmFiniteTypeProperStacks.points (ofAlgSpace PAlg))) ⊆
        ⋃ i : U.affineCover.I₀,
          Set.range (fun x : U.affineCover.X i => f (U.affineCover.f i x)) := by
      intro x _
      obtain ⟨u, rfl⟩ := hfSurj x
      let i := U.affineCover.idx u
      rcases U.affineCover.covers u with ⟨x, hx⟩
      exact Set.mem_iUnion.2 ⟨i, ⟨x, congrArg f hx⟩⟩
    obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover
      (fun i : U.affineCover.I₀ =>
        Set.range (fun x : U.affineCover.X i => f (U.affineCover.f i x)))
      (fun i => by
        have hUi : IsOpen (Set.range (U.affineCover.f i)) := by
          have : IsOpenImmersion (U.affineCover.f i) := U.affineCover.map_prop i
          exact (U.affineCover.f i).isOpenEmbedding.isOpen_range
        change IsOpen (Set.range (f ∘ U.affineCover.f i))
        rw [Set.range_comp]
        exact hfOpen _ hUi)
      hcover
    let toStack : Points P → StackPoints (ofAlgSpace PAlg) :=
      Points.lift (fun a : FieldPoint P =>
        (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (show ULift.{u + 1} (Discrete (P.obj (op a.S))) from ⟨⟨a.x⟩⟩)⟩ :
          StackPoints (ofAlgSpace PAlg))) (by
        rintro a b ⟨L, hL, i, j, h⟩
        have sub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj (.mk (op L))} (p q : M ⟶ N),
            p = q := fun p q => Subsingleton.elim p q
        exact Quot.sound ⟨L, hL, i, j, ⟨⟨homOfEq P h, homOfEq P h.symm, sub _ _, sub _ _⟩⟩⟩)
    let fromStack : StackPoints (ofAlgSpace PAlg) → Points P :=
      Quot.lift (fun a => Points.mk (⟨a.S, a.isSpecOfField, pt P a.x⟩ : FieldPoint P)) (by
        rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
        exact Points.sound ⟨L, hL, i, j, hom_eq P e.hom⟩)
    have hleft : Function.LeftInverse fromStack toStack := by
      refine Points.ind fun a => ?_
      change fromStack (toStack (Points.mk a)) = Points.mk a
      cases a
      dsimp only [toStack, fromStack]
      erw [Points.lift_mk] <;> rfl
    have schemePoint_map {S R : Scheme.{u}} (g : S ⟶ R) (x : S) :
        Points.map (yoneda.map g) (schemePoint S x) = schemePoint R (g x) := by
      simp only [schemePoint, Points.map_mk]
      refine Points.sound ⟨Spec (S.residueField x),
        ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        Spec.map (g.residueFieldMap x), ?_⟩
      simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
        Category.id_comp]
      exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g x).symm
    have htoStack_map {S : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack S) (ofAlgSpace PAlg)) (y : S) :
        toStack (Points.map (homOfStrongTrans t) (schemePoint S y)) =
          StackPoints.ofScheme t y := by
      let a := homOfStrongTrans t
      simp only [schemePoint, Points.map_mk]
      change toStack (Points.mk ⟨Spec (S.residueField y),
        ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.app (op (Spec (S.residueField y))) (S.fromSpecResidueField y)⟩) =
        Quot.mk _ ⟨Spec (S.residueField y),
          ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ⟨⟨PAlg.obj.map (S.fromSpecResidueField y).op (a.app (op S) (𝟙 S))⟩⟩⟩
      have hnat := NatTrans.naturality_apply a (S.fromSpecResidueField y).op (𝟙 S)
      have hcomp : (yoneda.obj S).map (S.fromSpecResidueField y).op (𝟙 S) =
          S.fromSpecResidueField y := by
        change S.fromSpecResidueField y ≫ 𝟙 S = S.fromSpecResidueField y
        exact Category.comp_id _
      rw [hcomp] at hnat
      dsimp only [toStack]
      erw [Points.lift_mk, hnat] <;> rfl
    have points_lift_of_isPullback {W A B C : SchemePresheaf.{u}}
        {k : W ⟶ A} {q : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
        (h : IsPullback k q f g) (x : Points A) (y : Points B)
        (hxy : Points.map f x = Points.map g y) :
        ∃ z : Points W, Points.map k z = x ∧ Points.map q z = y := by
      obtain ⟨a, rfl⟩ := Points.exists_rep x
      obtain ⟨b, rfl⟩ := Points.exists_rep y
      obtain ⟨L, hL, i, j, e⟩ := (points_mk_eq_iff).1
        (by simpa only [Points.map_mk] using hxy)
      have e' : f.app (op L) (A.map i.op a.x) = g.app (op L) (B.map j.op b.x) := by
        simpa [NatTrans.naturality_apply] using e
      obtain ⟨z, hz₁, hz₂⟩ :=
        ((Types.isPullback_iff _ _ _ _).1 (h.app (op L))).2.2 _ _ e'
      refine ⟨Points.mk ⟨L, hL, z⟩, ?_, ?_⟩
      · rw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, i, ?_⟩
        change A.map (𝟙 L).op (k.app (op L) z) = A.map i.op a.x
        rw [hz₁]
        simp
      · rw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, j, ?_⟩
        change B.map (𝟙 L).op (q.app (op L) z) = B.map j.op b.x
        rw [hz₂]
        simp
    have hchart (i : U.affineCover.I₀) (x : U.affineCover.X i) :
        toStack (Points.map
          (yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p)
          (schemePoint (U.affineCover.X i) x)) = f (U.affineCover.f i x) := by
      have hpoint :
          Points.map (yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p)
              (schemePoint (U.affineCover.X i) x) =
            Points.map (homOfStrongTrans p) (schemePoint U (U.affineCover.f i x)) := by
        rw [pointsMap_comp, schemePoint_map]
      rw [hpoint]
      exact htoStack_map p (U.affineCover.f i x)
    have pointsHomeomorph {F G : SchemePresheaf.{u}} (e : F ≅ G) :
        Points F ≃ₜ Points G := by
      refine Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv, ?_, ?_⟩
        (HodgeAtoms.Stack.pointsMap_continuous e.hom)
        (HodgeAtoms.Stack.pointsMap_continuous e.inv)
      · intro x
        rw [← pointsMap_comp, e.hom_inv_id, pointsMap_id]
      · intro x
        rw [← pointsMap_comp, e.inv_hom_id, pointsMap_id]
    have compact_of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G)
        (hG : CompactSpace (Points G)) : CompactSpace (Points F) := by
      let ePts := pointsHomeomorph e
      letI : CompactSpace (Points G) := hG
      exact Homeomorph.compactSpace ePts.symm
    have compact_of_qc {W : SchemePresheaf.{u}} {S : Scheme.{u}}
        (q : W ⟶ yoneda.obj S) (hq : IsQuasiCompactHom q) (hS : IsAffine S) :
        CompactSpace (Points W) := by
      have hPB : CompactSpace (Points (pullback q (yoneda.map (𝟙 S)))) :=
        hq S hS (𝟙 S)
      have hsq : IsPullback (𝟙 W) q q (𝟙 (yoneda.obj S)) := IsPullback.of_id_fst
      have e : W ≅ pullback q (yoneda.map (𝟙 S)) := by
        simpa using hsq.isoPullback
      exact compact_of_iso e hPB
    let qBase := pullback.fst r (yoneda.map s)
    let qX := pullback.fst φ qBase
    let qP := pullback.snd φ qBase
    let pMap := homOfStrongTrans p
    let chartP (i : U.affineCover.I₀) :
        yoneda.obj (U.affineCover.X i) ⟶ P :=
      yoneda.map (U.affineCover.f i) ≫ pMap
    let chartToY (i : U.affineCover.I₀) :
        yoneda.obj (U.affineCover.X i) ⟶ Y := chartP i ≫ qBase
    have hcoverP : (Set.univ : Set (Points P)) ⊆
        ⋃ i ∈ cover, Set.range (fun x : U.affineCover.X i =>
          Points.map (chartP i) (schemePoint (U.affineCover.X i) x)) := by
      intro x _
      have hmem := hcover (Set.mem_univ (toStack x))
      rcases Set.mem_iUnion.mp hmem with ⟨i, hmem⟩
      rcases Set.mem_iUnion.mp hmem with ⟨hi, hmem⟩
      rcases hmem with ⟨u, hu⟩
      have hstackEq : toStack x = toStack
          (Points.map (chartP i) (schemePoint (U.affineCover.X i) u)) :=
        hu.symm.trans (hchart i u).symm
      have hpointEq : x = Points.map (chartP i)
          (schemePoint (U.affineCover.X i) u) := by
        calc
          x = fromStack (toStack x) := (hleft x).symm
          _ = fromStack (toStack
              (Points.map (chartP i) (schemePoint (U.affineCover.X i) u))) :=
            congrArg fromStack hstackEq
          _ = _ := hleft _
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ⟨u, hpointEq.symm⟩⟩⟩
    have hQcompact : CompactSpace (Points (pullback φ qBase)) :=
      compact_points_pullback_of_finite_cover
        (S := fun i : U.affineCover.I₀ => U.affineCover.X i)
        chartP cover (fun _ => inferInstance) hcoverP (by
          intro i
          exact hφ (U.affineCover.X i) (chartToY i))
    let R := pullback (φ ≫ r) (yoneda.map s)
    let rX : R ⟶ X := pullback.fst (φ ≫ r) (yoneda.map s)
    let rV : R ⟶ yoneda.obj V := pullback.snd (φ ≫ r) (yoneda.map s)
    let pV : P ⟶ yoneda.obj V := pullback.snd r (yoneda.map s)
    let qV : pullback φ qBase ⟶ yoneda.obj V := qP ≫ pV
    have hqToRCond : qX ≫ (φ ≫ r) = qV ≫ yoneda.map s := by
      calc
        qX ≫ (φ ≫ r) = (qX ≫ φ) ≫ r := by simp [Category.assoc]
        _ = (qP ≫ qBase) ≫ r := by rw [pullback.condition]
        _ = qP ≫ (qBase ≫ r) := by simp [Category.assoc]
        _ = qP ≫ (pullback.fst r (yoneda.map s) ≫ r) := rfl
        _ = qP ≫ (pV ≫ yoneda.map s) := by rw [pullback.condition]
        _ = qV ≫ yoneda.map s := by simp [qV, Category.assoc]
    let qToR : pullback φ qBase ⟶ R :=
      pullback.lift qX qV hqToRCond
    let rToP : R ⟶ P := pullback.lift (rX ≫ φ) rV (by
      calc
        (rX ≫ φ) ≫ r = rX ≫ (φ ≫ r) := by simp [Category.assoc]
        _ = rV ≫ yoneda.map s := pullback.condition)
    have hrToPFst : rToP ≫ qBase = rX ≫ φ := by
      exact pullback.lift_fst _ _ _
    have hrToPSnd : rToP ≫ pV = rV := by
      exact pullback.lift_snd _ _ _
    have hrToQCond : rX ≫ φ = rToP ≫ qBase := hrToPFst.symm
    let rToQ : R ⟶ pullback φ qBase := pullback.lift rX rToP hrToQCond
    have hqToRFst : qToR ≫ rX = qX := pullback.lift_fst _ _ _
    have hqToRSnd : qToR ≫ rV = qV := pullback.lift_snd _ _ _
    have hrToQFst : rToQ ≫ qX = rX := pullback.lift_fst _ _ _
    have hrToQSnd : rToQ ≫ qP = rToP := pullback.lift_snd _ _ _
    have hqToP : qToR ≫ rToP = qP := by
      apply pullback.hom_ext
      · calc
          qToR ≫ rToP ≫ qBase = qToR ≫ (rToP ≫ qBase) := rfl
          _ = qToR ≫ (rX ≫ φ) := congrArg (fun k => qToR ≫ k) hrToPFst
          _ = qToR ≫ rX ≫ φ := rfl
          _ = qX ≫ φ := congrArg (fun k => k ≫ φ) hqToRFst
          _ = qP ≫ qBase := pullback.condition
      · calc
          qToR ≫ rToP ≫ pV = qToR ≫ (rToP ≫ pV) := rfl
          _ = qToR ≫ rV := congrArg (fun k => qToR ≫ k) hrToPSnd
          _ = qV := hqToRSnd
          _ = qP ≫ pV := rfl
    let e : pullback φ qBase ≅ R :=
      { hom := qToR
        inv := rToQ
        hom_inv_id := by
          apply pullback.hom_ext
          · calc
              qToR ≫ rToQ ≫ qX = qToR ≫ (rToQ ≫ qX) := rfl
              _ = qToR ≫ rX := congrArg (fun k => qToR ≫ k) hrToQFst
              _ = qX := hqToRFst
          · calc
              qToR ≫ rToQ ≫ qP = qToR ≫ (rToQ ≫ qP) := rfl
              _ = qToR ≫ rToP := congrArg (fun k => qToR ≫ k) hrToQSnd
              _ = qP := hqToP
              _ = 𝟙 _ ≫ qP := by simp
        inv_hom_id := by
          apply pullback.hom_ext
          · calc
              rToQ ≫ qToR ≫ rX = rToQ ≫ (qToR ≫ rX) := rfl
              _ = rToQ ≫ qX := congrArg (fun k => rToQ ≫ k) hqToRFst
              _ = rX := hrToQFst
              _ = 𝟙 _ ≫ rX := by simp
          · calc
              rToQ ≫ qToR ≫ rV = rToQ ≫ (qToR ≫ rV) := rfl
              _ = rToQ ≫ qV := congrArg (fun k => rToQ ≫ k) hqToRSnd
              _ = rToQ ≫ qP ≫ pV := by rfl
              _ = rToP ≫ pV := by
                calc
                  rToQ ≫ qP ≫ pV = (rToQ ≫ qP) ≫ pV := (Category.assoc _ _ _).symm
                  _ = rToP ≫ pV := congrArg (fun k => k ≫ pV) hrToQSnd
              _ = rV := hrToPSnd
              _ = 𝟙 _ ≫ rV := by simp }
    exact compact_of_iso e.symm hQcompact
  exact htarget

end HodgeAtoms.Stack
