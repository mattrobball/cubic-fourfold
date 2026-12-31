module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The open substacks `O k` of the double chart from the saturated presentation cover its
points, and each inclusion `o k` is representable by etale separated algebraic spaces and
stabilizer-preserving: a point of the double chart lifts after a finite surjective base
change to the scheme `S`, hence to some saturated affine `A k` and so to `O k` through the
2-cartesian square; representability by open immersions of schemes gives the three
representability properties. Piece-wise input for
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExists`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_points_rep"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsPointsRep
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (ι : ∀ k, A k ⟶ S)
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) :
    (∀ x : dmFiniteTypeProperStacks.points (twoFibreProductStack f' f''),
      ∃ k, x ∈ Set.range (stackPointsMap (o k))) ∧
    (∀ k, IsRepresentableWith (HoldsViaSome @Etale) (o k)) ∧
    (∀ k, IsRepresentableWith IsSeparatedHom (o k)) ∧
    (∀ k, IsStabilizerPreserving (o k)) := by
  refine ⟨fun x => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · induction x using Quot.ind with
    | mk a =>
      obtain ⟨S0, hS0, y⟩ := a
      let t : StackInGroupoids.Hom (schemeStack S0) (twoFibreProductStack f' f'') :=
        pointTrans (twoFibreProductStack f' f'').toSchPseudofunctor S0 y
      obtain ⟨R, Z, eZ, p, hpe, _hfin, _hflat, _hlfp, hsurj⟩ := hsrep S0 t
      haveI : Surjective p := hsurj
      have hS0copy := hS0
      obtain ⟨K, hK, ⟨eK⟩⟩ := hS0copy
      letI : Field K := hK.toField
      have hNonemptyS0 : Nonempty S0.carrier := by
        have h1 : Nonempty (Spec (CommRingCat.of K)) := inferInstance
        obtain ⟨s0⟩ := h1
        exact ⟨eK.inv s0⟩
      obtain ⟨s0⟩ := hNonemptyS0
      obtain ⟨z0, _hz0⟩ := hsurj.surj s0
      let L0 : Scheme.{u} := Spec (Z.residueField z0)
      have hL0 : IsSpecOfField L0 := IsSpecOfField.ofSpec _ (Field.toIsField _)
      let lam : L0 ⟶ Z := Z.fromSpecResidueField z0
      let r0 : R.space.obj (op L0) := eZ.hom.app (op L0) lam
      let c0 := R.objOf r0
      let σ0 : L0 ⟶ S := pt (yoneda.obj S) c0.fst
      let y0 : L0 := Classical.arbitrary _
      obtain ⟨k, a_pt, ha_pt⟩ := hιcov (σ0 y0)
      have hcommon : ∃ (Ω : Type u) (_ : Field Ω)
          (i : Spec (CommRingCat.of Ω) ⟶ Spec ((A k).residueField a_pt))
          (j : Spec (CommRingCat.of Ω) ⟶ Spec (L0.residueField y0)),
          i ≫ (A k).fromSpecResidueField a_pt ≫ (ι k) =
            j ≫ L0.fromSpecResidueField y0 ≫ σ0 := by
        let z : S := (ι k) a_pt
        let a := Spec.map ((ι k).residueFieldMap a_pt)
        let b : Spec (L0.residueField y0) ⟶ Spec (S.residueField z) :=
          Spec.map (eqToHom (congrArg S.residueField ha_pt) ≫ σ0.residueFieldMap y0)
        have ha_surj : Surjective a := ⟨fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
        have hb_surj : Surjective (Limits.pullback.snd a b) := inferInstance
        obtain ⟨w, -⟩ := hb_surj.surj (Classical.arbitrary (Spec (L0.residueField y0)))
        let P := Limits.pullback a b
        have : IsAffine P := inferInstance
        have : Nontrivial Γ(P, (⊤ : P.Opens)) :=
          (P.presheaf.germ ⊤ w trivial).hom.domain_nontrivial
        obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(P, (⊤ : P.Opens))
        let Ω := Γ(P, (⊤ : P.Opens)) ⧸ m
        let : Field Ω := Ideal.Quotient.field m
        let q : Spec (CommRingCat.of Ω) ⟶ P :=
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ P.isoSpec.inv
        refine ⟨Ω, inferInstance, q ≫ Limits.pullback.fst a b, q ≫ Limits.pullback.snd a b, ?_⟩
        have hfa : a ≫ S.fromSpecResidueField z = (A k).fromSpecResidueField a_pt ≫ (ι k) :=
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (ι k) a_pt
        have hgb : b ≫ S.fromSpecResidueField z = L0.fromSpecResidueField y0 ≫ σ0 := by
          dsimp only [b]
          rw [Spec.map_comp, Category.assoc]
          have heq : ∀ {z₁ z₂ : S} (hz : z₁ = z₂),
              Spec.map (eqToHom (congrArg S.residueField hz)) ≫ S.fromSpecResidueField z₁ =
                S.fromSpecResidueField z₂ := by
            rintro z₁ _ rfl; simp
          rw [heq ha_pt]
          exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField σ0 y0
        calc (q ≫ Limits.pullback.fst a b) ≫ (A k).fromSpecResidueField a_pt ≫ (ι k)
            = q ≫ Limits.pullback.fst a b ≫ a ≫ S.fromSpecResidueField z := by
              rw [← hfa, Category.assoc]
          _ = q ≫ Limits.pullback.snd a b ≫ b ≫ S.fromSpecResidueField z := by
              rw [Limits.pullback.condition_assoc]
          _ = (q ≫ Limits.pullback.snd a b) ≫ L0.fromSpecResidueField y0 ≫ σ0 := by
              rw [hgb]; simp only [Category.assoc]
      obtain ⟨Ω, hΩ, iΩ, jΩ, hcomm⟩ := hcommon
      letI : Field Ω := hΩ
      let L : Scheme.{u} := Spec (CommRingCat.of Ω)
      have hL : IsSpecOfField L := IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω)
      let ρ : L ⟶ L0 := jΩ ≫ L0.fromSpecResidueField y0
      let α : L ⟶ A k := iΩ ≫ (A k).fromSpecResidueField a_pt
      have hα : α ≫ (ι k) = ρ ≫ σ0 := by
        rw [Category.assoc, Category.assoc]
        exact hcomm
      let rL : R.space.obj (op L) := R.space.map ρ.op r0
      let cL := R.objOf rL
      let σL : L ⟶ S := pt (yoneda.obj S) cL.fst
      let τL : L ⟶ S0 := pt (yoneda.obj S0) cL.snd
      have hσL : σL = ρ ≫ σ0 := by
        have hr0 : R.toSource.app (op L0) r0 = σ0 := by
          rw [SpaceRep.toSource_app]; rfl
        have hnat := R.toSource.naturality_apply ρ.op r0
        rw [hr0] at hnat
        have h2 : R.toSource.app (op L) rL = σL := by
          rw [SpaceRep.toSource_app]; rfl
        rw [h2] at hnat
        simpa using hnat
      have hτL : τL = ρ ≫ lam ≫ p := by
        have hr0 : R.toBase.app (op L0) r0 = lam ≫ p := by
          have hcomp : (eZ.hom ≫ R.toBase).app (op L0) lam =
              (yoneda.map p).app (op L0) lam := by rw [hpe]
          show R.toBase.app (op L0) (eZ.hom.app (op L0) lam) = lam ≫ p
          simpa using hcomp
        have hnat := R.toBase.naturality_apply ρ.op r0
        rw [hr0] at hnat
        have h2 : R.toBase.app (op L) rL = τL := by
          rw [SpaceRep.toBase_app]; rfl
        rw [h2] at hnat
        simpa [Category.assoc] using hnat
      have htL : (t.app ⟨op L⟩).toFunctor.obj cL.snd =
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map τL.op.toLoc).toFunctor.obj y := by
        have h1 : (t.app ⟨op L⟩).toFunctor.obj cL.snd =
            ((twoFibreProductStack f' f'').toSchPseudofunctor.map
              (Pseudofunctor.ofPresheaf.objEquiv (op L) cL.snd).op.toLoc).toFunctor.obj y := by
          show ((Pseudofunctor.yonedaPullbackObj
              (twoFibreProductStack f' f'').toSchPseudofunctor S0 y).app ⟨op L⟩).toFunctor.obj
              cL.snd = _
          rw [Pseudofunctor.yonedaPullbackObj_app]
          exact Pseudofunctor.yonedaPullbackApp_toFunctor_obj _ S0 y ⟨op L⟩ cL.snd
        exact h1
      let αObj : (schemeStack (A k)).toSchPseudofunctor.obj ⟨op L⟩ :=
        ULift.up (Discrete.mk α)
      let îObj : (schemeStack S).toSchPseudofunctor.obj ⟨op L⟩ :=
        ((ofPresheafHom (yoneda.map (ι k))).app ⟨op L⟩).toFunctor.obj αObj
      have hî : îObj = cL.fst := by
        have hptî : pt (yoneda.obj S) îObj = α ≫ ι k := by
          show pt (yoneda.obj S)
              (((ofPresheafHom (yoneda.map (ι k))).app ⟨op L⟩).toFunctor.obj αObj) = α ≫ ι k
          show Pseudofunctor.ofPresheaf.objEquiv (op L)
              (((ofPresheafHom (yoneda.map (ι k))).app ⟨op L⟩).toFunctor.obj αObj) = α ≫ ι k
          calc Pseudofunctor.ofPresheaf.objEquiv (op L)
                (((ofPresheafHom (yoneda.map (ι k))).app ⟨op L⟩).toFunctor.obj αObj)
              = (yoneda.map (ι k)).app (op L)
                (Pseudofunctor.ofPresheaf.objEquiv (op L) αObj) :=
              Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
            _ = α ≫ ι k := rfl
        have hptc : pt (yoneda.obj S) cL.fst = α ≫ ι k :=
          hσL.trans hα.symm
        exact (Pseudofunctor.ofPresheaf.objEquiv (op L)).injective (hptî.trans hptc.symm)
      obtain ⟨cell, _hlift⟩ := (hcart k).exists_lift_isEquivalence
      let θ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op L⟩)).app αObj
      let eTot :
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map τL.op.toLoc).toFunctor.obj y ≅
            (((o k).app ⟨op L⟩).toFunctor.obj (((a k).app ⟨op L⟩).toFunctor.obj αObj)) := by
        refine (eqToIso htL.symm).trans (cL.iso.symm.trans ?_)
        refine (eqToIso (by rw [hî] : (s.app ⟨op L⟩).toFunctor.obj cL.fst =
          (s.app ⟨op L⟩).toFunctor.obj îObj)).trans ?_
        exact θ.symm
      have hmk := StackPoints.mk_eq_of_pullback_iso hS0 hL hL τL (𝟙 L)
        (eTot.trans ((Cat.Hom.toNatIso
          ((twoFibreProductStack f' f'').toSchPseudofunctor.mapId' ((𝟙 L).op.toLoc)
            (by simp))).app _).symm)
      refine ⟨k, Quot.mk _ ⟨L, hL, ((a k).app ⟨op L⟩).toFunctor.obj αObj⟩, ?_⟩
      rw [stackPointsMap_mk]
      exact hmk.symm
  · -- etale: the representing scheme map is an open immersion, hence etale
    refine ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, eZ, p, hpe, hpOpen⟩ := hopen k T t
    haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
    refine ⟨R, ⟨Z, eZ.hom, EtaleAtlas.of_isIso eZ.hom⟩, ?_⟩
    have hpre : yoneda.preimage (eZ.hom ≫ R.toBase) = p :=
      yoneda.map_injective (by rw [yoneda.map_preimage, hpe])
    show Etale (yoneda.preimage (eZ.hom ≫ R.toBase))
    rw [hpre]
    infer_instance
  · -- separated: the representing scheme map is an open immersion, hence separated
    refine ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, eZ, p, hpe, hpOpen⟩ := hopen k T t
    haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
    refine ⟨R, ?_⟩
    apply isSeparatedHom_of_presheaf_isSeparated
    have hpres : (MorphismProperty.presheaf @IsSeparated).RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsSeparated.{u}) (F := yoneda)
    haveI := hpres
    have hcomp : MorphismProperty.presheaf @IsSeparated (eZ.hom ≫ R.toBase) := by
      rw [hpe]
      exact MorphismProperty.relative_map inferInstance
    have hprecomp := MorphismProperty.RespectsIso.precomp
      (MorphismProperty.presheaf @IsSeparated) eZ.inv (eZ.hom ≫ R.toBase) hcomp
    simpa using hprecomp
  · -- stabilizer-preserving: representable by open immersions, via the representing
    -- scheme for the 2-fibre product over a point
    have hrepOpen : IsRepresentableWith
        (fun Y T (r : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) (o k) :=
      ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => hopen k T t⟩
    rw [isStabilizerPreserving_iff]
    intro T x
    let tι : (schemeStack T).toSchPseudofunctor.StrongTrans
        (twoFibreProductStack f' f'').toSchPseudofunctor :=
      pointTrans (twoFibreProductStack f' f'').toSchPseudofunctor T
        (((o k).app ⟨op T⟩).toFunctor.obj x)
    obtain ⟨R, hR⟩ := hrepOpen.2.2 T tι
    obtain ⟨Z, εZ, p, hεp, hpOpen⟩ := hR
    haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
    have htobj : (tι.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
        ((twoFibreProductStack f' f'').toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj
          (((o k).app ⟨op T⟩).toFunctor.obj x) := rfl
    let isoT : (tι.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        ((o k).app ⟨op T⟩).toFunctor.obj x :=
      (eqToIso htobj).trans
        ((Cat.Hom.toNatIso ((twoFibreProductStack f' f'').toSchPseudofunctor.mapId'
          ((𝟙 T).op.toLoc) (by simp))).app (((o k).app ⟨op T⟩).toFunctor.obj x))
    set pairObj : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x) →
        Limits.CategoricalPullback ((o k).app ⟨op T⟩).toFunctor
          (tι.app ⟨op T⟩).toFunctor :=
      fun e => ⟨x, ULift.up (Discrete.mk (𝟙 T)), e.trans isoT.symm⟩ with hpairObjdef
    have htoBase : ∀ β : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x),
        R.toBase.app (op T) (R.pointOf (pairObj β)) = 𝟙 T := by
      intro β
      rw [SpaceRep.toBase_app]
      obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf (pairObj β)))
      have hsnd : (R.objOf (R.pointOf (pairObj β))).snd =
          ULift.up (Discrete.mk (𝟙 T)) := by
        apply ULift.ext
        apply Discrete.ext
        exact Discrete.eq_of_hom ((Limits.CategoricalPullback.π₂ _ _).mapIso e).hom
      rw [hsnd]
      rfl
    have hσ : ∀ β : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x),
        ∃ σ : T ⟶ Z, σ ≫ p = 𝟙 T ∧
          yoneda.map σ = yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv := by
      intro β
      refine ⟨yoneda.preimage (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv), ?_,
        yoneda.map_preimage _⟩
      apply yoneda.map_injective
      calc yoneda.map (yoneda.preimage
              (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫ p)
          = (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫ yoneda.map p := by
            rw [yoneda.map_comp, yoneda.map_preimage]
        _ = yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ R.toBase := by
            rw [← hεp]
            have hassoc :
                (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫
                    (εZ.hom ≫ R.toBase) =
                  yonedaEquiv.symm (R.pointOf (pairObj β)) ≫
                    (εZ.inv ≫ εZ.hom) ≫ R.toBase := by
              simp only [Category.assoc]
            rw [hassoc, εZ.inv_hom_id, Category.id_comp]
        _ = yoneda.map (𝟙 T) := by
            apply (CategoryTheory.yonedaEquiv).injective
            have h1 : CategoryTheory.yonedaEquiv
                (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ R.toBase) =
                R.toBase.app (op T) (R.pointOf (pairObj β)) := by
              rw [CategoryTheory.yonedaEquiv_comp]
              simp
            rw [h1, htoBase β, CategoryTheory.yonedaEquiv_yoneda_map]
    have hpairIso : ∀ β₁ β₂ : (((o k).app ⟨op T⟩).toFunctor.obj x ≅
          ((o k).app ⟨op T⟩).toFunctor.obj x),
        Nonempty (pairObj β₁ ≅ pairObj β₂) := by
      intro β₁ β₂
      obtain ⟨σ₁, hσ₁p, hσ₁eq⟩ := hσ β₁
      obtain ⟨σ₂, hσ₂p, hσ₂eq⟩ := hσ β₂
      have hσσ : σ₁ = σ₂ := (CategoryTheory.cancel_mono p).mp (hσ₁p.trans hσ₂p.symm)
      have hyy : R.pointOf (pairObj β₁) = R.pointOf (pairObj β₂) := by
        have e1 : yonedaEquiv.symm (R.pointOf (pairObj β₁)) =
            yoneda.map σ₁ ≫ εZ.hom := by
          rw [hσ₁eq, Category.assoc, εZ.inv_hom_id, Category.comp_id]
        have e2 : yonedaEquiv.symm (R.pointOf (pairObj β₂)) =
            yoneda.map σ₂ ≫ εZ.hom := by
          rw [hσ₂eq, Category.assoc, εZ.inv_hom_id, Category.comp_id]
        have hsymm : yonedaEquiv.symm (R.pointOf (pairObj β₁)) =
            yonedaEquiv.symm (R.pointOf (pairObj β₂)) := by
          rw [e1, e2, hσσ]
        have h3 := congrArg CategoryTheory.yonedaEquiv hsymm
        simpa using h3
      exact (R.pointOf_eq_iff).mp hyy
    constructor
    · intro α α' hα
      haveI : IsIso α := by
        have := (twoFibreProductStack f' f'').isGroupoid T
        infer_instance
      haveI : IsIso α' := by
        have := (twoFibreProductStack f' f'').isGroupoid T
        infer_instance
      set γ : x ⟶ x := α ≫ (asIso α').inv with hγdef
      have hγ : ((o k).app ⟨op T⟩).toFunctor.map γ = 𝟙 _ := by
        simp [hγdef, hα]
      let morph : pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α')) ⟶
          pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α')) :=
        ⟨γ, 𝟙 _, by
          show ((o k).app ⟨op T⟩).toFunctor.map γ ≫
              (pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α'))).iso.hom =
            (pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α'))).iso.hom ≫
              (tι.app ⟨op T⟩).toFunctor.map (𝟙 _)
          simp [hpairObjdef, hγ, Category.assoc]⟩
      haveI : Subsingleton (pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α')) ⟶
          pairObj (((o k).app ⟨op T⟩).toFunctor.mapIso (asIso α'))) :=
        R.subsingleton_hom (op T) _ _
      have heq : morph = 𝟙 _ := Subsingleton.elim _ _
      have hγid : γ = 𝟙 x := by
        have h4 := congrArg Limits.CategoricalPullback.Hom.fst heq
        simpa [morph] using h4
      calc α = γ ≫ α' := by
            simp [hγdef, Category.assoc]
        _ = α' := by rw [hγid, Category.id_comp]
    · intro α
      haveI : IsIso α := by
        have := (twoFibreProductStack f' f'').isGroupoid T
        infer_instance
      obtain ⟨e⟩ := hpairIso (asIso α) (Iso.refl _)
      refine ⟨e.hom.fst, ?_⟩
      have hsndid : e.hom.snd = 𝟙 _ := Discrete.hom_eq
      have h1 : (pairObj (Iso.refl _)).iso.hom = isoT.inv := by
        show ((Iso.refl _).trans isoT.symm).hom = isoT.inv
        simp
      have h2 : (pairObj (asIso α)).iso.hom = α ≫ isoT.inv := by
        show ((asIso α).trans isoT.symm).hom = α ≫ isoT.inv
        simp
      have hw' : ((o k).app ⟨op T⟩).toFunctor.map e.hom.fst ≫ isoT.inv = α ≫ isoT.inv := by
        have h := e.hom.w
        rw [hsndid, CategoryTheory.Functor.map_id, Category.comp_id, h1, h2] at h
        exact h
      exact (CategoryTheory.cancel_mono isoT.inv).mp hw'

end HodgeAtoms.Stack
