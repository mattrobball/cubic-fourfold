module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If the atlas `a0 : h_U0 ⟶ W0` is surjective on stack points, then for every test
scheme `T`, every `t : h_T ⟶ W0`, every algebraic-space representation `R` of the
2-fibre product `h_U0 ×_{a0, W0, t} h_T`, and every étale presentation `π` of the
representing space of `R`, the morphism of schemes `π.U ⟶ T` corresponding to
`π.a ≫ R.toBase` is surjective: a point of `T` gives a field point of `W0`, which
lifts through `a0` to a field point of `U0`, hence to a point of the representing
space over a field extension, and thence through the étale atlas to a point of
`π.U` over the given point (a step of `finite_groupoid_atlas_finite`). -/
@[blueprint "finite_groupoid_atlas_cover_surjective"]
theorem finiteGroupoid_atlas_cover_surjective (W0 : StackInGroupoids.{u}) (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (R : SpaceRep a0 t) (π : EtalePresentation R.space)
    (p : π.U ⟶ T) (hp : yoneda.map p = π.a ≫ R.toBase) :
    Surjective p := by
  classical
  refine ⟨fun s => ?_⟩
  have hΦa := (Classical.choose_spec (stackPoints_map_continuous a0)).2
  obtain ⟨u, hu⟩ := ha0surj (show dmFiniteTypeProperStacks.points W0 from
    StackPoints.ofScheme t s)
  have hsurj : Function.Surjective (StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U0).toSchPseudofunctor)) :=
    (isHomeomorph_stackPointsOfScheme_id U0).surjective
  obtain ⟨s0, hs0⟩ := hsurj u
  have key : (show dmFiniteTypeProperStacks.points W0 from
        StackPoints.ofScheme a0 s0) =
      (show dmFiniteTypeProperStacks.points W0 from StackPoints.ofScheme t s) := by
    have key1 : (show dmFiniteTypeProperStacks.points W0 from
          StackPoints.ofScheme a0 s0) =
        (Classical.choose (stackPoints_map_continuous a0))
          (show dmFiniteTypeProperStacks.points (schemeStack U0) from
            StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U0).toSchPseudofunctor) s0) := by
      have hS0 : IsSpecOfField (Spec (U0.residueField s0)) :=
        ⟨U0.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩
      have hmk0 : StackPoints.ofScheme a0 s0 = StackPoints.mk
          ⟨Spec (U0.residueField s0), hS0,
            (W0.toSchPseudofunctor.map (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
              ((a0.app (.mk (op U0))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ := rfl
      have hmkid : StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U0).toSchPseudofunctor) s0 =
          StackPoints.mk
            ⟨Spec (U0.residueField s0), hS0,
              ((schemeStack U0).toSchPseudofunctor.map
                  (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
                (((Pseudofunctor.StrongTrans.id
                      (schemeStack U0).toSchPseudofunctor).app
                    (.mk (op U0))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ := rfl
      have hiso : StackPoints.mk
            ⟨Spec (U0.residueField s0), hS0,
              (a0.app ⟨op (Spec (U0.residueField s0))⟩).toFunctor.obj
                (((schemeStack U0).toSchPseudofunctor.map
                    (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
                  (((Pseudofunctor.StrongTrans.id
                        (schemeStack U0).toSchPseudofunctor).app
                      (.mk (op U0))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩)))⟩ =
          StackPoints.mk
            ⟨Spec (U0.residueField s0), hS0,
              (W0.toSchPseudofunctor.map (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
                ((a0.app (.mk (op U0))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ :=
        StackPoints.mk_eq_of_pullback_iso hS0 hS0 hS0 (𝟙 _) (𝟙 _)
          ((Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapId
              (.mk (op (Spec (U0.residueField s0)))))).app _ ≪≫
            (Cat.Hom.toNatIso (a0.naturality
                (U0.fromSpecResidueField s0).op.toLoc)).app _ ≪≫
            (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapId
              (.mk (op (Spec (U0.residueField s0)))))).symm.app _)
      rw [hmk0, ← hiso, hmkid]
      exact (hΦa ⟨Spec (U0.residueField s0), hS0,
        ((schemeStack U0).toSchPseudofunctor.map
            (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
          (((Pseudofunctor.StrongTrans.id
                (schemeStack U0).toSchPseudofunctor).app
              (.mk (op U0))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩).symm
    rw [key1, hs0, hu]
  have heqv : ∀ {a b : StackFieldPoint W0.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
    intro a b h
    induction h with
    | rel a b hab => exact hab
    | refl a =>
      exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
    | symm a b _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans a b c _ _ ihab ihbc =>
      exact StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp ihab) (StackPoints.rel_iff.mp ihbc))
  have hS0 : IsSpecOfField (Spec (U0.residueField s0)) :=
    ⟨U0.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩
  have hmkA : StackPoints.ofScheme a0 s0 = StackPoints.mk
      ⟨Spec (U0.residueField s0), hS0,
        (W0.toSchPseudofunctor.map (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
          ((a0.app (.mk (op U0))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ := rfl
  have hmkT : StackPoints.ofScheme t s = StackPoints.mk
      ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W0.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))⟩ := rfl
  have keyS : StackPoints.ofScheme a0 s0 = StackPoints.ofScheme t s := key
  rw [hmkA, hmkT, StackPoints.mk_eq_mk] at keyS
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp (heqv keyS)
  have hpull : ∀ {S₁ S₂ W : Scheme.{u}} (i : S₁ ⟶ S₂) (t : S₂ ⟶ W),
      ((schemeStack W).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S₂ ⟶ W)) from ⟨⟨t⟩⟩) =
        (show ULift.{u + 1} (Discrete (S₁ ⟶ W)) from ⟨⟨i ≫ t⟩⟩) := fun i t => rfl
  have hpull_id : ∀ {W S' : Scheme.{u}} (t : S' ⟶ W),
      ((schemeStack W).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
        (show ULift.{u + 1} (Discrete (S' ⟶ W)) from ⟨⟨t⟩⟩) := by
    intro W S' t
    rw [hpull t (𝟙 W), Category.comp_id]
  have eL : (a0.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ U0)) from
          ⟨⟨i ≫ U0.fromSpecResidueField s0⟩⟩) ≅
      (t.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ T)) from
          ⟨⟨j ≫ T.fromSpecResidueField s⟩⟩) :=
    (a0.app (.mk (op L))).toFunctor.mapIso
        (eqToIso (hpull i (U0.fromSpecResidueField s0))).symm ≪≫
      (Cat.Hom.toNatIso (a0.naturality i.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (Spec (U0.residueField s0) ⟶ U0)) from
          ⟨⟨U0.fromSpecResidueField s0⟩⟩) ≪≫
      (W0.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso
        ((a0.app (.mk (op (Spec (U0.residueField s0))))).toFunctor.mapIso
          (eqToIso (hpull_id (U0.fromSpecResidueField s0))).symm ≪≫
         (Cat.Hom.toNatIso (a0.naturality
            (U0.fromSpecResidueField s0).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩)) ≪≫
      e ≪≫
      (W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (t.naturality (T.fromSpecResidueField s).op.toLoc)).symm.app
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≪≫
         (t.app (.mk (op (Spec (T.residueField s))))).toFunctor.mapIso
          (eqToIso (hpull_id (T.fromSpecResidueField s)))) ≪≫
      (Cat.Hom.toNatIso (t.naturality j.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (Spec (T.residueField s) ⟶ T)) from
          ⟨⟨T.fromSpecResidueField s⟩⟩) ≪≫
      (t.app (.mk (op L))).toFunctor.mapIso (eqToIso (hpull j (T.fromSpecResidueField s)))
  obtain ⟨hsubL, hneL⟩ := isSpecOfField_subsingleton hL
  letI := hsubL
  letI := hneL
  let P : Limits.CategoricalPullback (a0.app (.mk (op L))).toFunctor
      (t.app (.mk (op L))).toFunctor :=
    ⟨(show ULift.{u + 1} (Discrete (L ⟶ U0)) from
        ⟨⟨i ≫ U0.fromSpecResidueField s0⟩⟩),
     (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨j ≫ T.fromSpecResidueField s⟩⟩), eL⟩
  haveI : (R.equiv (op L)).IsEquivalence := R.isEquivalence _
  haveI : (R.equiv (op L)).EssSurj := Functor.IsEquivalence.essSurj
  obtain ⟨w, ⟨isoR⟩⟩ := Functor.EssSurj.mem_essImage (R.equiv (op L)) P
  obtain ⟨⟨xR⟩⟩ := w
  have hxR : R.toBase.app (op L) xR = j ≫ T.fromSpecResidueField s := by
    rw [R.toBase_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom isoR.hom.snd
  have hg : yonedaEquiv.symm xR ≫ R.toBase =
      yoneda.map (j ≫ T.fromSpecResidueField s) := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, hxR, yonedaEquiv_yoneda_map]
  have hr := π.isEtaleAtlas.relativelyRepresentable
  have hcomp : hr.fst' (yonedaEquiv.symm xR) ≫ p =
      hr.snd (yonedaEquiv.symm xR) ≫ (j ≫ T.fromSpecResidueField s) := by
    apply yoneda.map_injective
    calc yoneda.map (hr.fst' (yonedaEquiv.symm xR) ≫ p)
        = yoneda.map (hr.fst' (yonedaEquiv.symm xR)) ≫ π.a ≫ R.toBase := by
          rw [yoneda.map_comp, hp]
      _ = yoneda.map (hr.snd (yonedaEquiv.symm xR)) ≫
            (yonedaEquiv.symm xR ≫ R.toBase) := by
          rw [hr.map_fst',
            ← Category.assoc (hr.fst (yonedaEquiv.symm xR)) π.a R.toBase, hr.w,
            Category.assoc]
      _ = yoneda.map (hr.snd (yonedaEquiv.symm xR)) ≫
            yoneda.map (j ≫ T.fromSpecResidueField s) := by rw [hg]
      _ = yoneda.map (hr.snd (yonedaEquiv.symm xR) ≫ (j ≫ T.fromSpecResidueField s)) := by
          simp only [yoneda.map_comp]
  have hsurjSnd : Surjective (hr.snd (yonedaEquiv.symm xR)) :=
    π.isEtaleAtlas.surjective_snd _
  obtain ⟨b0, hb0⟩ := hsurjSnd.surj (Classical.arbitrary L)
  refine ⟨hr.fst' (yonedaEquiv.symm xR) b0, ?_⟩
  have happ := congrArg (fun f : hr.pullback (yonedaEquiv.symm xR) ⟶ T => f b0) hcomp
  simp only [Scheme.Hom.comp_apply] at happ
  rw [happ, hb0]
  exact T.fromSpecResidueField_apply s _

end HodgeAtoms.Stack
