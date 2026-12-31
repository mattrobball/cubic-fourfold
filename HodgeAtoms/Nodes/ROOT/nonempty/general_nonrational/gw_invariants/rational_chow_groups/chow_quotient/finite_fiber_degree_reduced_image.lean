module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».chow.closed_substack_point_generic_of_atlas_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A field point of `X` at the generic point of the image `V` lifts to `V`; the fibre of `W ⟶ X`
over it is the fibre of `q : W ⟶ V` over the lift, and `q` is finite representable when `W ⟶ X` is
obtained from a finite representable `p`. -/
@[blueprint "stack_finite_fiber_degree_reduced_image"]
theorem finitePointFiberDegree_reduced_image {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom S X)
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hfac : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.W.inclusionOver X).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (W.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} =
      Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left))) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      q.left ∧
    ∃ rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack,
      Nonempty (((show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
          V.W.toStack.toSchPseudofunctor from rV) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X V.W).left)) ≅
        (show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
          X.X.toSchPseudofunctor from r)) ∧
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
      finitePointFiberDegree ((ClosedSubstack.inclusionOver S W.W).left.vcomp p.left) r =
        finitePointFiberDegree q.left rV := by
  classical
  have hfin_map : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (f : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda f)
      p.left := by
    refine ⟨hfin.1, hfin.2.1, fun T' t' => ?_⟩
    obtain ⟨R', U', e, hU'⟩ := hfin.2.2 T' t'
    exact ⟨R', U', T', yoneda.preimage (e.hom ≫ R'.toBase), hU',
      ⟨Arrow.isoMk e (Iso.refl _) (by simp)⟩⟩
  have hq_map : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (f : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda f)
      q.left := finitePointFiberDegree_reduced_image_representable p W V q hfac hfin_map
  have hq : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      q.left := by
    refine ⟨hq_map.1, hq_map.2.1, fun T' t' => ?_⟩
    obtain ⟨R', U', V', f, hf, ⟨e⟩⟩ := hq_map.2.2 T' t'
    let eL : yoneda.obj U' ≅ R'.space := Arrow.leftFunc.mapIso e
    let eR : V' ≅ T' := yoneda.preimageIso (Arrow.rightFunc.mapIso e)
    have hpre : yoneda.preimage (eL.hom ≫ R'.toBase) = f ≫ eR.hom := by
      apply yoneda.map_injective
      simp [eL, eR, Functor.map_comp]
    have : IsFinite f := hf
    exact ⟨R', U', eL, hpre ▸ inferInstance⟩
  refine ⟨hq, ?_⟩
  · let baseSpec : Scheme := Spec (CommRingCat.of F)
    let baseObj : X.X.toSchPseudofunctor.obj ⟨op baseSpec⟩ :=
      (r.app ⟨op baseSpec⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (baseSpec ⟶ baseSpec)) from ⟨⟨𝟙 baseSpec⟩⟩)
    let baseField : StackFieldPoint X.X.toSchPseudofunctor :=
      ⟨baseSpec, ⟨CommRingCat.of F, Field.toIsField _, ⟨Iso.refl _⟩⟩, baseObj⟩
    let P : X.X.toSchPseudofunctor.ObjectProperty := V.W.objects
    letI : P.IsClosedUnderMapObj := V.W.isClosedUnderMapObj
    let atlas : StackInGroupoids.Hom (schemeStack U) X.X :=
      t.vcomp (ClosedSubstack.inclusionOver X V.W).left
    have hξ : StackPoints.ofScheme r (IsLocalRing.closedPoint F) ∈
        closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} :=
      subset_closure (Set.mem_singleton _)
    rw [hgen] at hξ
    obtain ⟨y, hy⟩ := hξ
    let ySpec : Scheme := Spec (U.residueField y)
    let yMap : ySpec ⟶ U := U.fromSpecResidueField y
    let yBaseObj : X.X.toSchPseudofunctor.obj ⟨op U⟩ :=
      (P.ι.app ⟨op U⟩).toFunctor.obj
        ((t.app ⟨op U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
    let ySource : (schemeStack U).toSchPseudofunctor.obj ⟨op ySpec⟩ :=
      show ULift.{u + 1} (Discrete (ySpec ⟶ U)) from ⟨⟨yMap⟩⟩
    let yObj : X.X.toSchPseudofunctor.obj ⟨op ySpec⟩ :=
      (P.ι.app ⟨op ySpec⟩).toFunctor.obj
        ((t.app ⟨op ySpec⟩).toFunctor.obj ySource)
    let yField : StackFieldPoint X.X.toSchPseudofunctor :=
      ⟨ySpec, ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, yObj⟩
    have hyclass : (Quot.mk _ ⟨yField.S, yField.isSpecOfField, yField.x⟩ :
        StackPoints X.X) = StackPoints.ofScheme atlas y := by
      unfold StackPoints.ofScheme StackPoints.ofObj
      apply Quot.sound
      refine ⟨ySpec, yField.isSpecOfField, 𝟙 ySpec, 𝟙 ySpec, ?_⟩
      exact ⟨(X.X.toSchPseudofunctor.map (𝟙 ySpec).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (atlas.naturality yMap.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩
    have hbaseclass : (Quot.mk _ ⟨baseField.S, baseField.isSpecOfField, baseField.x⟩ :
        StackPoints X.X) = StackPoints.ofScheme r (IsLocalRing.closedPoint F) := by
      unfold StackPoints.ofScheme StackPoints.ofObj
      apply Quot.sound
      let L : Scheme := Spec (baseSpec.residueField (IsLocalRing.closedPoint F))
      have hL : IsSpecOfField L := by
        exact ⟨CommRingCat.of F, Field.toIsField _, ⟨asIso (Spec.map
          (AlgebraicGeometry.Scheme.Spec.residueFieldIsoOfField
            (IsLocalRing.closedPoint F)).inv)⟩⟩
      refine ⟨L, hL, baseSpec.fromSpecResidueField (IsLocalRing.closedPoint F), 𝟙 L, ?_⟩
      exact ⟨(Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op L⟩)).symm.app
        ((X.X.toSchPseudofunctor.map
          (baseSpec.fromSpecResidueField (IsLocalRing.closedPoint F)).op.toLoc).toFunctor.obj
            baseObj)⟩
    have hclass :
        (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨baseField.S, baseField.isSpecOfField, baseField.x⟩) =
        (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨yField.S, yField.isSpecOfField, yField.x⟩) := by
      change (Quot.mk _ ⟨baseField.S, baseField.isSpecOfField, baseField.x⟩ :
        StackPoints X.X) = Quot.mk _ ⟨yField.S, yField.isSpecOfField, yField.x⟩
      exact hbaseclass.trans (hy.symm.trans hyclass.symm)
    have hyin : V.W.objects.prop ⟨op yField.S⟩ yField.x :=
      ((t.app ⟨op ySpec⟩).toFunctor.obj ySource).property
    have hbasein : V.W.objects.prop ⟨op baseField.S⟩ baseField.x :=
      V.W.mem_of_points_eq baseField yField hclass hyin
    have hfield : ∀ (T : Scheme.{u}), IsSpecOfField T →
        ∀ g : (schemeStack baseSpec).toSchPseudofunctor.obj ⟨op T⟩,
          V.W.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj g) := by
      intro T hT g
      let fieldPoint : StackFieldPoint X.X.toSchPseudofunctor :=
        ⟨T, hT, (r.app ⟨op T⟩).toFunctor.obj g⟩
      have hfieldClass :
          (Quot.mk _ ⟨fieldPoint.S, fieldPoint.isSpecOfField, fieldPoint.x⟩ :
            StackPoints X.X) =
          Quot.mk _ ⟨baseField.S, baseField.isSpecOfField, baseField.x⟩ := by
        cases g with
        | up g => cases g with
          | mk f =>
            apply Quot.sound
            refine ⟨T, hT, 𝟙 T, f, ?_⟩
            have hNat :
                (r.app ⟨op T⟩).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ baseSpec)) from ⟨⟨f⟩⟩) ≅
                  (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj baseObj := by
              let idArg : ULift.{u + 1} (Discrete (baseSpec ⟶ baseSpec)) :=
                ⟨⟨𝟙 baseSpec⟩⟩
              have hmap : ((schemeStack baseSpec).toSchPseudofunctor.map
                  f.op.toLoc).toFunctor.obj idArg =
                  (show ULift.{u + 1} (Discrete (T ⟶ baseSpec)) from ⟨⟨f⟩⟩) := rfl
              rw [← hmap]
              exact (Cat.Hom.toNatIso (r.naturality f.op.toLoc)).app idArg
            exact ⟨(Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op T⟩)).app
              fieldPoint.x ≪≫ hNat⟩
      exact V.W.mem_of_points_eq fieldPoint baseField hfieldClass hbasein
    have hmap : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (g : (schemeStack baseSpec).toSchPseudofunctor.obj T),
          V.W.objects.prop T ((r.app T).toFunctor.obj g) := by
      intro T g
      exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints r V.W hfield T g
    let rV : StackInGroupoids.Hom (schemeStack baseSpec) V.W.toStack :=
      V.W.lift r hmap
    have hrcomp :
        rV ≫ (ClosedSubstack.inclusionOver X V.W).left = r := by
      change Pseudofunctor.StrongTrans.vcomp rV P.ι = r
      simpa [rV, P] using V.W.lift_comp_inclusion r hmap
    have h2cell : Nonempty (((show (schemeStack baseSpec).toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from rV) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X V.W).left)) ≅
        (show (schemeStack baseSpec).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from r)) := by
      exact ⟨eqToIso hrcomp⟩
    have hdense :
        closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ := by
      have hpoint :
          StackPoints.ofScheme (rV.vcomp (ClosedSubstack.inclusionOver X V.W).left)
            (IsLocalRing.closedPoint F) = StackPoints.ofScheme r (IsLocalRing.closedPoint F) := by
        change StackPoints.ofScheme (rV ≫ (ClosedSubstack.inclusionOver X V.W).left)
          (IsLocalRing.closedPoint F) = StackPoints.ofScheme r (IsLocalRing.closedPoint F)
        rw [← hrcomp]
        rfl
      have hgeneric := ClosedSubstack.point_generic_of_atlas_closure X V.W
        (StackPoints.ofScheme r (IsLocalRing.closedPoint F)) t ht hts hgen
        (T := baseSpec)
        ((rV.app ⟨op baseSpec⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (baseSpec ⟶ baseSpec)) from ⟨⟨𝟙 baseSpec⟩⟩))
        (IsLocalRing.closedPoint F) (by
          change StackPoints.ofScheme (rV.vcomp (ClosedSubstack.inclusionOver X V.W).left)
            (IsLocalRing.closedPoint F) = StackPoints.ofScheme r (IsLocalRing.closedPoint F)
          exact hpoint)
      change IsGenericPoint (StackPoints.ofScheme rV (IsLocalRing.closedPoint F)) Set.univ
      exact hgeneric
    have hfin' : IsRepresentableWith
        (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (f : Z ⟶ yoneda.obj T) =>
          MorphismProperty.map (@IsFinite.{u}) yoneda f)
        p.left := by
      refine ⟨hfin.1, hfin.2.1, fun T' t' => ?_⟩
      obtain ⟨R', U', e, hU'⟩ := hfin.2.2 T' t'
      exact ⟨R', U', T', yoneda.preimage (e.hom ≫ R'.toBase), hU',
        ⟨Arrow.isoMk e (Iso.refl _) (by simp)⟩⟩
    have hq' : IsRepresentableWith
        (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (f : Z ⟶ yoneda.obj T) =>
          MorphismProperty.map (@IsFinite.{u}) yoneda f)
        q.left := by
      refine ⟨hq.1, hq.2.1, fun T' t' => ?_⟩
      obtain ⟨R', U', e, hU'⟩ := hq.2.2 T' t'
      exact ⟨R', U', T', yoneda.preimage (e.hom ≫ R'.toBase), hU',
        ⟨Arrow.isoMk e (Iso.refl _) (by simp)⟩⟩
    have hdegree :
        finitePointFiberDegree ((ClosedSubstack.inclusionOver S W.W).left.vcomp p.left) r =
          finitePointFiberDegree q.left rV :=
      finitePointFiberDegree_reduced_image_degree p W V q hfac hfin' hq' r rV h2cell
    exact ⟨rV, h2cell, hdense, hdegree⟩

end HodgeAtoms.Stack
