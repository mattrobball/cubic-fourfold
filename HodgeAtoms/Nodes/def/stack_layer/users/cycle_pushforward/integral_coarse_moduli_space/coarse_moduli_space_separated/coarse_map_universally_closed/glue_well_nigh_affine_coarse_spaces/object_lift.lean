module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every object of `X` lifts, along a jointly surjective family of étale scheme maps, to charts
`W i`, with the chart index allowed to depend on the piece of the family. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_object_lift"]
theorem glue_wellNighAffine_coarseSpaces_objectLift (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_cov : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (stackPointsMap (f i))) :
    ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (J : Type u) (U : J → Scheme.{u}) (idx : J → I) (φ : ∀ j, U j ⟶ T),
        (∀ j, Etale (φ j)) ∧
        (∀ t : T, ∃ j, ∃ p : U j, φ j p = t) ∧
        (∀ j, ∃ z : (W (idx j)).toSchPseudofunctor.obj ⟨op (U j)⟩,
          Nonempty (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj z ≅
            (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj x)) := by
  intro T x
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    pointTrans X.toSchPseudofunctor T x
  have hR : ∀ i, ∃ R : SpaceRep (f i) t, ∃ π : EtalePresentation R.space,
      Etale (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro i
    obtain ⟨R, hR⟩ := (hf_et i).2.2 T t
    obtain ⟨π, hπ⟩ := hR
    exact ⟨R, π, hπ⟩
  choose R π hπ using hR
  refine ⟨I, fun i => (π i).U, id, fun i => yoneda.preimage ((π i).a ≫ (R i).toBase),
    hπ, ?_, ?_⟩
  · intro s
    have rel_of_eqvGen : ∀ {a b : StackFieldPoint X.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
      intro a b h
      induction h with
      | rel a b hab => exact hab
      | refl a => exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
      | symm a b _ ih =>
          obtain ⟨L, hL, i1, j1, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
          exact StackPoints.rel_iff.mpr ⟨L, hL, j1, i1, ⟨e.symm⟩⟩
      | trans a b c _ _ ih1 ih2 => exact StackPoints.rel_iff.mpr (StackPoints.rel_trans (StackPoints.rel_iff.mp ih1) (StackPoints.rel_iff.mp ih2))
    obtain ⟨i, hi⟩ := hf_cov (StackPoints.ofObj x s : dmFiniteTypeProperStacks.points X)
    obtain ⟨q, hq⟩ := hi
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, z⟩ := a
      rw [stackPointsMap_mk] at hq
      have heq : StackPoints.mk ⟨S, hS, ((f i).app ⟨op S⟩).toFunctor.obj z⟩ =
          StackPoints.mk ⟨Spec (T.residueField s),
            ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj x⟩ :=
        hq
      obtain ⟨L, hL, iL, jL, ⟨e⟩⟩ :=
        StackPoints.rel_iff.mp (rel_of_eqvGen (StackPoints.mk_eq_mk.mp heq))
      let zL := ((W i).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj z
      let wmap : L ⟶ T := jL ≫ T.fromSpecResidueField s
      let eiso : ((f i).app ⟨op L⟩).toFunctor.obj zL ≅
          (X.toSchPseudofunctor.map wmap.op.toLoc).toFunctor.obj x :=
        (Cat.Hom.toNatIso ((f i).naturality iL.op.toLoc)).app z ≪≫ e ≪≫
          ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
            (T.fromSpecResidueField s).op.toLoc jL.op.toLoc)).app x).symm
      let cL : Limits.CategoricalPullback ((f i).app ⟨op L⟩).toFunctor
          (t.app ⟨op L⟩).toFunctor :=
        ⟨zL, ULift.up (Discrete.mk wmap), eiso⟩
      let y : (R i).space.obj (op L) := (R i).pointOf cL
      have hsnd : ((R i).objOf y).snd = ULift.up (Discrete.mk wmap) := by
        have e2 : Nonempty (cL ≅ (R i).objOf y) :=
          (R i).pointOf_eq_iff.mp (by rw [(R i).pointOf_objOf])
        obtain ⟨e2⟩ := e2
        have h := (Limits.CategoricalPullback.π₂ _ _).mapIso e2
        apply ULift.ext
        apply Discrete.ext
        exact Discrete.eq_of_hom h.inv
      have hbase : (R i).toBase.app (op L) y = wmap := by
        rw [SpaceRep.toBase_app, hsnd]
        rfl
      obtain ⟨l0⟩ := (isSpecOfField_subsingleton hL).2
      let hr := (π i).isEtaleAtlas.relativelyRepresentable
      let W := hr.pullback (yonedaEquiv.symm y)
      let fst' : W ⟶ (π i).U := hr.fst' _
      let sndm : W ⟶ L := hr.snd _
      have hPB : CategoryTheory.IsPullback (yoneda.map fst') (yoneda.map sndm) (π i).a
          (yonedaEquiv.symm y) :=
        hr.isPullback' _
      have hs : Surjective sndm := (π i).isEtaleAtlas.surjective_snd _
      obtain ⟨w0, hw0⟩ := @Scheme.Hom.surjective _ _ sndm hs l0
      have hmap : fst' ≫ yoneda.preimage ((π i).a ≫ (R i).toBase) = sndm ≫ wmap := by
        have key : yoneda.map (fst' ≫ yoneda.preimage ((π i).a ≫ (R i).toBase)) =
            yoneda.map (sndm ≫ wmap) := by
          rw [Functor.map_comp, Functor.map_preimage yoneda ((π i).a ≫ (R i).toBase),
            Functor.map_comp, ← CategoryTheory.Category.assoc, hPB.w,
            CategoryTheory.Category.assoc]
          congr 1
          have h2 : yonedaEquiv (yonedaEquiv.symm y ≫ (R i).toBase) =
              yonedaEquiv (yoneda.map wmap) := by
            rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply, hbase]
          exact yonedaEquiv.injective h2
        have h3 := congrArg yonedaEquiv key
        rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
      refine ⟨i, fst' w0, ?_⟩
      have hpt := congrArg (fun φ : W ⟶ T => φ w0) hmap
      simpa [wmap, Scheme.Hom.comp_apply, hw0, Scheme.fromSpecResidueField_apply] using hpt
  · intro i
    let y : (R i).space.obj (op (π i).U) := (π i).a.app (op (π i).U) (𝟙 (π i).U)
    let c := (R i).objOf y
    have hbase : (R i).toBase.app (op (π i).U) y =
        yoneda.preimage ((π i).a ≫ (R i).toBase) := by
      show ((π i).a ≫ (R i).toBase).app (op (π i).U) (𝟙 (π i).U) = _
      have hpre : yoneda.preimage ((π i).a ≫ (R i).toBase) =
          yonedaEquiv ((π i).a ≫ (R i).toBase) := by
        rw [← yonedaEquiv_yoneda_map (yoneda.preimage ((π i).a ≫ (R i).toBase)),
          Functor.map_preimage]
      rw [hpre, yonedaEquiv_apply]
    have hsnd : c.snd =
        ULift.up (Discrete.mk (yoneda.preimage ((π i).a ≫ (R i).toBase))) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (π i).U)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (π i).U) c.snd = _
      rw [← (R i).toBase_app]
      exact hbase
    have hobj : (t.app ⟨op (π i).U⟩).toFunctor.obj c.snd =
        (X.toSchPseudofunctor.map
          (yoneda.preimage ((π i).a ≫ (R i).toBase)).op.toLoc).toFunctor.obj x := by
      rw [hsnd]
      rfl
    exact ⟨c.fst, ⟨c.iso ≪≫ eqToIso hobj⟩⟩

end HodgeAtoms.Stack
