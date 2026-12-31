module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "exists_unit_eq_chart_ratio.etale_site_cover_and_factor"]
theorem etale_site_cover_and_factor {X : StackInGroupoids.{u}}
    {V0 UW : Scheme.{u}}
    (pV0 : StackInGroupoids.Hom (schemeStack V0) X)
    (hpV0 : IsRepresentableWith (HoldsViaSome @Etale) pV0)
    (tW : StackInGroupoids.Hom (schemeStack UW) X)
    (htW : IsRepresentableWith (HoldsViaSome @Etale) tW)
    (hRange : ∀ w : UW, StackPoints.ofScheme tW w ∈ Set.range (StackPoints.ofScheme pV0)) :
    ∃ (ZR : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (β : ZR ⟶ ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩)
      (_ : ZR ⟶ ⟨AlgSpace.ofScheme.obj V0, pV0, hpV0⟩),
      Presieve.singleton β ∈ etalePrecoverage X.toSchPseudofunctor
        ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩ ∧
      ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ ZR.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) ZR.v) t =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (g ≫ β.φ).hom) tW) t := by
  let S_pf := X.toSchPseudofunctor
  obtain ⟨R, πR, hπR_et⟩ := hpV0.2.2 UW tW
  let UR := πR.U
  let f_base : UR ⟶ UW := yoneda.preimage (πR.a ≫ R.toBase)
  let f_src : UR ⟶ V0 := yoneda.preimage (πR.a ≫ SpaceRep.toSource R)
  have hf_base_eq : yoneda.map f_base = πR.a ≫ R.toBase := yoneda.map_preimage _
  have hf_src_eq : yoneda.map f_src = πR.a ≫ SpaceRep.toSource R := yoneda.map_preimage _
  have hf_base_et : Etale f_base := hπR_et
  let qZR : StackInGroupoids.Hom (schemeStack UR) X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f_base)).vcomp tW
  have hqZR_et : IsRepresentableWith (HoldsViaSome @Etale) qZR :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ tW
      (HodgeAtoms.Stack.schemeMap_isRepresentableWith f_base hf_base_et) htW
  let ZR : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj UR, qZR, hqZR_et⟩
  let Wsch : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj UW, tW, htW⟩
  let V0et : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj V0, pV0, hpV0⟩
  let β : ZR ⟶ Wsch :=
    ⟨AlgSpace.ofScheme.map f_base,
      @Iso.refl ((ofAlgSpace ZR.V).toSchPseudofunctor ⟶ S_pf)
        Pseudofunctor.StrongTrans.homCategory qZR⟩
  -- Build the 2-iso `qZR ≅ ofPresheafHom (yoneda.map f_src) ≫ pV0`.
  have eToSource : R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pV0 tW ≅
      HodgeAtoms.Stack.ofPresheafHom (SpaceRep.toSource R) := by
    have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack V0).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj V0).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj V0).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    exact Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (by intros; exact thin b _ _ _ _)))
      (by intros; ext x; exact thin _ _ _ _ _)
  have eV : HodgeAtoms.Stack.ofPresheafHom (yoneda.map f_src) ≅
      HodgeAtoms.Stack.ofPresheafHom πR.a ≫
        R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pV0 tW := by
    rw [hf_src_eq]
    exact Pseudofunctor.ofPresheafMapComp πR.a (SpaceRep.toSource R) ≪≫
      whiskerLeftIso _ eToSource.symm
  have eQ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map f_base) ≅
      HodgeAtoms.Stack.ofPresheafHom πR.a ≫
        R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pV0 tW := by
    rw [hf_base_eq]
    exact Pseudofunctor.ofPresheafMapComp πR.a R.toBase ≪≫
      whiskerLeftIso _ R.bicategoricalEquivalenceToBase.symm
  let hIso : @Iso ((ofAlgSpace ZR.V).toSchPseudofunctor ⟶ S_pf)
      Pseudofunctor.StrongTrans.homCategory qZR
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f_src) ≫ pV0) :=
    (whiskerRightIso eV pV0 ≪≫
      (α_ _ _ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (twoFibreProductComm.{u, u + 1} pV0 tW)) ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso eQ.symm tW).symm
  let γ : ZR ⟶ V0et := ⟨AlgSpace.ofScheme.map f_src, hIso⟩
  refine ⟨ZR, β, γ, ⟨?_, ?_⟩, ?_⟩
  · intro A g hg
    cases hg
    change IsEtaleSpaceHom (AlgSpace.ofScheme.map f_base)
    exact (HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff UW UR f_base).mp hf_base_et
  · intro x
    refine ⟨ZR, β, Presieve.singleton_self β, ?_⟩
    refine Points.ind (fun b => ?_) x
    obtain ⟨K, hK, ⟨eS⟩⟩ := b.isSpecOfField
    let : Field K := hK.toField
    let eS' : b.S ≅ Spec (CommRingCat.of K) := eS
    let fW : Spec (CommRingCat.of K) ⟶ UW := eS'.inv ≫ b.x
    let w : UW := fW (IsLocalRing.closedPoint K)
    have hxb : Points.mk b = schemePoint UW w := by
      have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K UW fW
      refine Points.sound ⟨Spec (CommRingCat.of K), ⟨K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
        eS'.inv, Spec.map (UW.descResidueField (UW.stalkClosedPointTo fW)), ?_⟩
      exact hres.symm
    obtain ⟨v, hv⟩ := hRange w
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj] at hv
    let fpV : StackFieldPoint S_pf :=
      ⟨Spec (V0.residueField v), ⟨V0.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (S_pf.map (V0.fromSpecResidueField v).op.toLoc).toFunctor.obj
          ((pV0.app ⟨op V0⟩).toFunctor.obj (show (schemeStack V0).toSchPseudofunctor.obj ⟨op V0⟩ from ⟨⟨𝟙 V0⟩⟩))⟩
    let fpW : StackFieldPoint S_pf :=
      ⟨Spec (UW.residueField w), ⟨UW.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (S_pf.map (UW.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((tW.app ⟨op UW⟩).toFunctor.obj (show (schemeStack UW).toSchPseudofunctor.obj ⟨op UW⟩ from ⟨⟨𝟙 UW⟩⟩))⟩
    have hv' : StackPoints.mk fpV = StackPoints.mk fpW :=
      (StackPoints.mk_eq_quot_mk fpV).trans (hv.trans (StackPoints.mk_eq_quot_mk fpW).symm)
    have hEqv : Relation.EqvGen StackPoints.Rel fpV fpW := StackPoints.mk_eq_mk.mp hv'
    let Lifts (p : StackFieldPoint S_pf) : Prop :=
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ p.S) (g₁ : L ⟶ V0),
        Nonempty ((pV0.app ⟨op L⟩).toFunctor.obj
            (show (schemeStack V0).toSchPseudofunctor.obj ⟨op L⟩ from ⟨⟨g₁⟩⟩) ≅
          (S_pf.map i.op.toLoc).toFunctor.obj p.x)
    have isSpecSubNe : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      rintro S ⟨Kf, hKf, ⟨eKf⟩⟩
      let : Field Kf := hKf.toField
      have hSub : Subsingleton (Spec Kf) := ⟨fun a b =>
        PrimeSpectrum.ext (((Ideal.eq_bot_or_top a.asIdeal).resolve_right a.isPrime.ne_top).trans
          ((Ideal.eq_bot_or_top b.asIdeal).resolve_right b.isPrime.ne_top).symm)⟩
      have hNe : Nonempty (Spec Kf) := ⟨Classical.choice (inferInstance : Nonempty (PrimeSpectrum Kf))⟩
      exact ⟨⟨fun a b => by
        rw [← Scheme.hom_inv_apply eKf a, ← Scheme.hom_inv_apply eKf b,
          hSub.elim (eKf.hom a) (eKf.hom b)]⟩, ⟨eKf.inv (Classical.choice hNe)⟩⟩
    have step : ∀ {a b : StackFieldPoint S_pf}, StackPoints.Rel a b → Lifts a → Lifts b := by
      rintro a b hrel ⟨L, hL, i, g₁, ⟨e⟩⟩
      obtain ⟨M, hM, i₁, i₂, ⟨α⟩⟩ := StackPoints.rel_iff.mp hrel
      have hiSurj : Surjective i := ⟨fun s =>
        ⟨Classical.choice (isSpecSubNe hL).2, (isSpecSubNe a.isSpecOfField).1.elim _ s⟩⟩
      have hsndSurj : Surjective (pullback.snd i i₁) := inferInstance
      obtain ⟨z, _⟩ := hsndSurj.surj (Classical.choice (isSpecSubNe hM).2)
      let F := Spec ((pullback i i₁).residueField z)
      have hF : IsSpecOfField F := ⟨(pullback i i₁).residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let πL : F ⟶ L := (pullback i i₁).fromSpecResidueField z ≫ pullback.fst i i₁
      let πM : F ⟶ M := (pullback i i₁).fromSpecResidueField z ≫ pullback.snd i i₁
      have hComm : πL ≫ i = πM ≫ i₁ := by
        simp only [πL, πM, Category.assoc, pullback.condition]
      have hNat1 : (pV0.app ⟨op F⟩).toFunctor.obj
          (show (schemeStack V0).toSchPseudofunctor.obj ⟨op F⟩ from ⟨⟨πL ≫ g₁⟩⟩) ≅
          (S_pf.map πL.op.toLoc).toFunctor.obj
            ((pV0.app ⟨op L⟩).toFunctor.obj (show (schemeStack V0).toSchPseudofunctor.obj ⟨op L⟩ from ⟨⟨g₁⟩⟩)) :=
        (Cat.Hom.toNatIso (pV0.naturality πL.op.toLoc)).app
          (show (schemeStack V0).toSchPseudofunctor.obj ⟨op L⟩ from ⟨⟨g₁⟩⟩)
      let eF : (pV0.app ⟨op F⟩).toFunctor.obj
          (show (schemeStack V0).toSchPseudofunctor.obj ⟨op F⟩ from ⟨⟨πL ≫ g₁⟩⟩) ≅
          (S_pf.map (πM ≫ i₂).op.toLoc).toFunctor.obj b.x :=
        hNat1 ≪≫
          (S_pf.map πL.op.toLoc).toFunctor.mapIso e ≪≫
          ((Cat.Hom.toNatIso (S_pf.mapComp i.op.toLoc πL.op.toLoc)).app a.x).symm ≪≫
          eqToIso (congrArg (fun m : F ⟶ a.S => (S_pf.map m.op.toLoc).toFunctor.obj a.x) hComm) ≪≫
          (Cat.Hom.toNatIso (S_pf.mapComp i₁.op.toLoc πM.op.toLoc)).app a.x ≪≫
          (S_pf.map πM.op.toLoc).toFunctor.mapIso α ≪≫
          ((Cat.Hom.toNatIso (S_pf.mapComp i₂.op.toLoc πM.op.toLoc)).app b.x).symm
      exact ⟨F, hF, πM ≫ i₂, πL ≫ g₁, ⟨eF⟩⟩
    have stepIff : ∀ {a b : StackFieldPoint S_pf},
        Relation.EqvGen StackPoints.Rel a b → (Lifts a ↔ Lifts b) := by
      intro a b h
      induction h with
      | refl _ => exact Iff.rfl
      | rel a b h =>
        refine ⟨step h, step ?_⟩
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hLiftsV : Lifts fpV := by
      let idV0 : (schemeStack V0).toSchPseudofunctor.obj ⟨op V0⟩ := ⟨⟨𝟙 V0⟩⟩
      have hv_eq : ((schemeStack V0).toSchPseudofunctor.map (V0.fromSpecResidueField v).op.toLoc).toFunctor.obj idV0 =
          (⟨⟨V0.fromSpecResidueField v⟩⟩ : (schemeStack V0).toSchPseudofunctor.obj ⟨op fpV.S⟩) := by
        change (⟨⟨V0.fromSpecResidueField v ≫ 𝟙 V0⟩⟩ : (schemeStack V0).toSchPseudofunctor.obj ⟨op fpV.S⟩) = _
        rw [Category.comp_id]
      refine ⟨fpV.S, fpV.isSpecOfField, 𝟙 fpV.S, V0.fromSpecResidueField v, ⟨?_⟩⟩
      exact eqToIso (congrArg (pV0.app ⟨op fpV.S⟩).toFunctor.obj hv_eq.symm) ≪≫
        (Cat.Hom.toNatIso (pV0.naturality (V0.fromSpecResidueField v).op.toLoc)).app idV0 ≪≫
        ((Cat.Hom.toNatIso (S_pf.mapId ⟨op fpV.S⟩)).app fpV.x).symm
    obtain ⟨L, hL, i₂, g₁, ⟨eIso⟩⟩ := (stepIff hEqv).mp hLiftsV
    let g₂ : L ⟶ UW := i₂ ≫ UW.fromSpecResidueField w
    let idUW : (schemeStack UW).toSchPseudofunctor.obj ⟨op UW⟩ := ⟨⟨𝟙 UW⟩⟩
    have hg₂_eq : ((schemeStack UW).toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj idUW =
        (⟨⟨g₂⟩⟩ : (schemeStack UW).toSchPseudofunctor.obj ⟨op L⟩) := by
      change (⟨⟨g₂ ≫ 𝟙 UW⟩⟩ : (schemeStack UW).toSchPseudofunctor.obj ⟨op L⟩) = ⟨⟨g₂⟩⟩
      rw [Category.comp_id]
    let eL : (pV0.app ⟨op L⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅ (tW.app ⟨op L⟩).toFunctor.obj ⟨⟨g₂⟩⟩ :=
      eIso ≪≫
        ((Cat.Hom.toNatIso (S_pf.mapComp (UW.fromSpecResidueField w).op.toLoc i₂.op.toLoc)).app _).symm ≪≫
        ((Cat.Hom.toNatIso (tW.naturality g₂.op.toLoc)).app idUW).symm ≪≫
        eqToIso (congrArg (tW.app ⟨op L⟩).toFunctor.obj hg₂_eq)
    let cL : CategoricalPullback (pV0.app ⟨op L⟩).toFunctor (tW.app ⟨op L⟩).toFunctor :=
      ⟨⟨⟨g₁⟩⟩, ⟨⟨g₂⟩⟩, eL⟩
    have := R.isEquivalence (op L)
    let ER := (R.equiv (op L)).asEquivalence
    let rL : R.space.obj (op L) := pt R.space (ER.inverse.obj cL)
    have hrL_eq : (⟨⟨rL⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op L⟩) =
        ER.inverse.obj cL := by
      exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := R.space) (op L)).symm_apply_apply (ER.inverse.obj cL)
    have hrL : R.toBase.app (op L) rL = g₂ := by
      have h1 : pt (yoneda.obj UW) (ER.functor.obj (ER.inverse.obj cL)).snd = g₂ :=
        hom_eq (yoneda.obj UW) (ER.counitIso.app cL).hom.snd
      have h2 : R.toBase.app (op L) rL = pt (yoneda.obj UW) ((R.equiv (op L)).obj ⟨⟨rL⟩⟩).snd := rfl
      rw [h2, hrL_eq]; exact h1
    let yR : Points R.space := Points.mk ⟨L, hL, rL⟩
    obtain ⟨uR, huR⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πR.a πR.isEtaleAtlas yR
    refine ⟨schemePoint UR uR, ?_⟩
    change Points.map (yoneda.map f_base) (schemePoint UR uR) = Points.mk b
    rw [hf_base_eq]
    have hcomp : Points.map (πR.a ≫ R.toBase) (schemePoint UR uR) =
        Points.map R.toBase (Points.map πR.a (schemePoint UR uR)) := by
      simp only [schemePoint, Points.map_mk]
      rfl
    have huR' : Points.map πR.a (schemePoint UR uR) = yR := huR
    rw [hcomp, huR', hxb]
    simp only [yR, Points.map_mk]
    change Points.mk ⟨L, hL, R.toBase.app (op L) rL⟩ = schemePoint UW w
    rw [hrL]
    exact Points.sound ⟨L, hL, 𝟙 L, i₂, by
      change 𝟙 L ≫ g₂ = i₂ ≫ UW.fromSpecResidueField w
      exact Category.id_comp g₂⟩
  · intro T g t
    let g' : T ⟶ UR := yoneda.preimage g.hom
    have hg' : yoneda.map g' = g.hom := yoneda.map_preimage _
    have hgb : (g ≫ β.φ).hom = yoneda.map (g' ≫ f_base) := by
      change g.hom ≫ yoneda.map f_base = yoneda.map (g' ≫ f_base)
      rw [← hg', Functor.map_comp]
      rfl
    have h1 : dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) ZR.v) t =
        StackPoints.ofScheme tW (f_base (g' t)) := by
      change dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f_base)) tW)) t = _
      rw [← hg']
      exact (StackPoints.ofScheme_precomp _ g' t).trans (StackPoints.ofScheme_precomp tW f_base (g' t))
    have h2 : dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (g ≫ β.φ).hom) tW) t =
        StackPoints.ofScheme tW (f_base (g' t)) := by
      rw [hgb]
      exact StackPoints.ofScheme_precomp tW (g' ≫ f_base) t
    exact h1.trans h2.symm

end HodgeAtoms.Stack
