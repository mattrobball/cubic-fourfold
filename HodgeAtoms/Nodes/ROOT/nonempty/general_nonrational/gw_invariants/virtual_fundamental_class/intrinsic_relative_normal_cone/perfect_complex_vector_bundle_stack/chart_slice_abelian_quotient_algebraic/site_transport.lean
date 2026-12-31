module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.quotient_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.CategoryTheory.Sites.Localization.LocalizationComposite
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableEquivalence
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the abelian quotient stack `[B/A]` along an equivalence of sites `Θ`,
retaining the image of each torsor point under the quotient map. -/
theorem csa_siteTransportWithComponent {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{0} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (Θ : D ⥤ C) [Θ.IsEquivalence]
    (hK : Θ.inducedTopology J = K) {A B : Sheaf J AddCommGrpCat.{1}} (d : A ⟶ B)
    {A' B' : Sheaf K AddCommGrpCat.{1}} (d' : A' ⟶ B')
    (a : A'.obj ≅ Θ.op ⋙ A.obj) (b : B'.obj ≅ Θ.op ⋙ B.obj)
    (h : d'.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft Θ.op d.hom) :
    ∃ η : Θ.op.toPseudofunctor.comp (abelianQuotientStack J A B d) ⟶
        abelianQuotientStack K A' B' d',
      (∀ V : D, (η.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
      ∀ (t : D) (x : sliceQuotientObjects J A B d (Θ.obj t)) (W : Over t)
        (p : x.torsor.sheaf.obj.obj (op ((Over.post Θ).obj W))),
        let y : sliceQuotientObjects K A' B' d' t := (η.app ⟨op t⟩).toFunctor.obj x
        ∃ q : y.torsor.sheaf.obj.obj (op W),
          y.toB W q = b.inv.app (op W.left) (x.toB ((Over.post Θ).obj W) p) := by
  classical
  haveI hcont : Θ.IsContinuous K J := hK ▸ inferInstance
  haveI hcocont : Θ.IsCocontinuous K J := by
    refine ⟨fun {U S} hS => ?_⟩
    rw [← hK]
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine J.superset_covering ?_ hS
    intro V f hf
    let Z := Θ.objPreimage V
    let e : Θ.obj Z ≅ V := Θ.objObjPreimageIso V
    obtain ⟨g, hg⟩ := Θ.map_surjective (e.hom ≫ f)
    refine ⟨Z, g, e.inv, ?_, ?_⟩
    · change S (Θ.map g)
      rw [hg]
      exact S.downward_closed hf e.hom
    · rw [hg, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let P (t : D) : Over t ⥤ Over (Θ.obj t) := Over.post (X := t) Θ
  have hPcont : ∀ t : D,
      (P t).IsContinuous (K.over t) (J.over (Θ.obj t)) :=
    fun t => Stacks.CategoryTheory.Functor.isContinuous_overPost K J Θ t
  have hPcocont : ∀ t : D,
      (P t).IsCocontinuous (K.over t) (J.over (Θ.obj t)) :=
    fun t => inferInstance
  let aS (t : D) :
      (A'.over t).obj ≅ (P t).op ⋙ (A.over (Θ.obj t)).obj :=
    Functor.isoWhiskerLeft (Over.forget t).op a
  let bS (t : D) :
      (B'.over t).obj ≅ (P t).op ⋙ (B.over (Θ.obj t)).obj :=
    Functor.isoWhiskerLeft (Over.forget t).op b
  let d₁ (t : D) : A'.over t ⟶ B'.over t :=
    (K.overPullback AddCommGrpCat t).map d'
  let d₂ (t : D) : A.over (Θ.obj t) ⟶ B.over (Θ.obj t) :=
    (J.overPullback AddCommGrpCat (Θ.obj t)).map d
  have hS : ∀ t : D, (d₁ t).hom ≫ (bS t).hom =
      (aS t).hom ≫ Functor.whiskerLeft (P t).op (d₂ t).hom := by
    intro t
    apply NatTrans.ext
    funext W
    dsimp only [d₁, d₂, aS, bS, P]
    exact congrArg (fun α : A'.obj ⟶ Θ.op ⋙ B.obj => α.app (op W.unop.left)) h
  let Φ (t : D) : sliceQuotientObjects J A B d (Θ.obj t) ⥤
      sliceQuotientObjects K A' B' d' t := by
    letI : (P t).IsContinuous (K.over t) (J.over (Θ.obj t)) := hPcont t
    letI : (P t).IsCocontinuous (K.over t) (J.over (Θ.obj t)) := hPcocont t
    exact quotientTransport (F := P t)
      (A₁ := A'.over t) (B₁ := B'.over t) (d₁ := d₁ t)
      (A₂ := A.over (Θ.obj t)) (B₂ := B.over (Θ.obj t)) (d₂ := d₂ t)
      (aS t) (bS t) (hS t)
  have hΦequiv : ∀ t : D, (Φ t).IsEquivalence := by
    intro t
    letI : (P t).IsContinuous (K.over t) (J.over (Θ.obj t)) := hPcont t
    letI : (P t).IsCocontinuous (K.over t) (J.over (Θ.obj t)) := hPcocont t
    haveI : (P t).IsEquivalence := by
      rw [show P t = (Over.postEquiv t Θ.asEquivalence).functor from rfl]
      infer_instance
    haveI hEc : (Over.postEquiv t Θ.asEquivalence).functor.IsContinuous
        (K.over t) (J.over (Θ.obj t)) := by
      change (P t).IsContinuous (K.over t) (J.over (Θ.obj t))
      exact hPcont t
    haveI hEco : (Over.postEquiv t Θ.asEquivalence).functor.IsCocontinuous
        (K.over t) (J.over (Θ.obj t)) := by
      change (P t).IsCocontinuous (K.over t) (J.over (Θ.obj t))
      exact hPcocont t
    haveI hEfunCo : Θ.asEquivalence.functor.IsCocontinuous K J := by
      change Θ.IsCocontinuous K J
      exact hcocont
    haveI hGcocont : Θ.asEquivalence.inverse.IsCocontinuous J K := by
      have hG : Θ.asEquivalence.inverse.inducedTopology K = J :=
        Stacks.CategoryTheory.inducedTopology_symm_of_equivalence Θ.asEquivalence J K hK
      refine ⟨fun {U S} hS => ?_⟩
      rw [← hG, Functor.mem_inducedTopology_iff_of_isCoverDense]
      refine K.superset_covering ?_ hS
      intro V f hf
      let Z := Θ.asEquivalence.inverse.objPreimage V
      let e : Θ.asEquivalence.inverse.obj Z ≅ V :=
        Θ.asEquivalence.inverse.objObjPreimageIso V
      obtain ⟨g, hg⟩ := Θ.asEquivalence.inverse.map_surjective (e.hom ≫ f)
      refine ⟨Z, g, e.inv, ?_, ?_⟩
      · change S (Θ.asEquivalence.inverse.map g)
        rw [hg]
        exact S.downward_closed hf e.hom
      · rw [hg, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    haveI hEinvC : (Over.postEquiv t Θ.asEquivalence).inverse.IsContinuous
        (J.over (Θ.obj t)) (K.over t) :=
      CategoryTheory.Equivalence.isContinuous_postEquiv_inverse
        (e := Θ.asEquivalence) (J := K) (K := J) (X := t)
    haveI hEinvCo : (Over.postEquiv t Θ.asEquivalence).inverse.IsCocontinuous
        (J.over (Θ.obj t)) (K.over t) :=
      CategoryTheory.Equivalence.isCocontinuous_postEquiv_inverse
        (e := Θ.asEquivalence) (J := K) (K := J) (X := t)
    exact quotientTransport_isEquivalence (Over.postEquiv t Θ.asEquivalence)
      (aS t) (bS t) (hS t)
  have hEqToIsoJ : ∀ {U : C} {X Y : sliceQuotientObjects J A B d U} (h : X = Y),
      (eqToHom h).toIso = eqToIso (congrArg QuotientObject.torsor h) := by
    intro U X Y h
    subst h
    rfl
  have hEqToIsoK : ∀ {U : D} {X Y : sliceQuotientObjects K A' B' d' U} (h : X = Y),
      (eqToHom h).toIso = eqToIso (congrArg QuotientObject.torsor h) := by
    intro U X Y h
    subst h
    rfl
  have hEqToIsoJ_app : ∀ {U : C} {X Y : sliceQuotientObjects J A B d U} (h : X = Y)
      (W : (Over U)ᵒᵖ) (p : X.torsor.sheaf.obj.obj W),
      ((eqToHom h).toIso.hom.hom.hom.app W) p =
        eqToHom (congrArg (fun Z : QuotientObject (J.over U)
            (A.over U) (B.over U) ((J.overPullback AddCommGrpCat.{1} U).map d) =>
            Z.torsor.sheaf.obj.obj W) h) p := by
    intro U X Y h W p
    subst h
    rfl
  have hEqToIsoK_app : ∀ {U : D} {X Y : sliceQuotientObjects K A' B' d' U} (h : X = Y)
      (W : (Over U)ᵒᵖ) (p : X.torsor.sheaf.obj.obj W),
      ((eqToHom h).toIso.hom.hom.hom.app W) p =
        eqToHom (congrArg (fun Z : QuotientObject (K.over U)
            (A'.over U) (B'.over U) ((K.overPullback AddCommGrpCat.{1} U).map d') =>
            Z.torsor.sheaf.obj.obj W) h) p := by
    intro U X Y h W p
    subst h
    rfl
  have hEqToIsoJ_app_fun : ∀ {U : C} {X Y : sliceQuotientObjects J A B d U} (h : X = Y)
      (W : (Over U)ᵒᵖ) (p : X.torsor.sheaf.obj.obj W),
      (ConcreteCategory.hom ((eqToHom h).toIso.hom.hom.hom.app W)).toFun p =
        eqToHom (congrArg (fun Z : QuotientObject (J.over U)
            (A.over U) (B.over U) ((J.overPullback AddCommGrpCat.{1} U).map d) =>
            Z.torsor.sheaf.obj.obj W) h) p := by
    intro U X Y h W p
    subst h
    rfl
  have hEqToIsoK_app_fun : ∀ {U : D} {X Y : sliceQuotientObjects K A' B' d' U} (h : X = Y)
      (W : (Over U)ᵒᵖ) (p : X.torsor.sheaf.obj.obj W),
      (ConcreteCategory.hom ((eqToHom h).toIso.hom.hom.hom.app W)).toFun p =
        eqToHom (congrArg (fun Z : QuotientObject (K.over U)
            (A'.over U) (B'.over U) ((K.overPullback AddCommGrpCat.{1} U).map d') =>
            Z.torsor.sheaf.obj.obj W) h) p := by
    intro U X Y h W p
    subst h
    rfl
  have hcomp_app_type : ∀ {α β γ : Type 1} (f : α ⟶ β) (g : β ⟶ γ) (x : α),
      (ConcreteCategory.hom (f ≫ g)).toFun x =
        (ConcreteCategory.hom g).toFun ((ConcreteCategory.hom f).toFun x) := by
    intro α β γ f g x
    exact ConcreteCategory.comp_apply f g x
  have hmap_comp_fun : ∀ {E : Type 1} [Category.{1} E] (F : E ⥤ Type 1)
      {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) (q : F.obj X),
      (ConcreteCategory.hom (F.map g)).toFun
        ((ConcreteCategory.hom (F.map f)).toFun q) =
      (ConcreteCategory.hom (F.map (f ≫ g))).toFun q := by
    intro E _ F X Y Z f g q
    have h := ConcreteCategory.comp_apply (F.map f) (F.map g) q
    rw [← Functor.map_comp] at h
    exact h.symm
  have hcast_eq_type : ∀ {α β : Type 1} (e₁ e₂ : α = β) (x : α),
      cast e₁ x = cast e₂ x := by
    intro α β e₁ e₂ x
    rw [Subsingleton.elim e₁ e₂]
  have hcast₂_lemma : ∀ (t : D) (W : (Over t)ᵒᵖ)
      (x : sliceQuotientObjects J A B d (Θ.obj t))
      (g : Θ.obj t ⟶ Θ.obj t) (hg : g = 𝟙 (Θ.obj t))
      (p : ((Φ t).obj ((QuotientObject.pullbackFunctor J A B d g).obj x)).torsor.sheaf.obj.obj W),
      cast (congrArg (fun Z : QuotientObject (K.over t)
          (A'.over t) (B'.over t) ((K.overPullback AddCommGrpCat.{1} t).map d') =>
          Z.torsor.sheaf.obj.obj W)
        (congrArg (fun f : Θ.obj t ⟶ Θ.obj t =>
          (Φ t).obj ((QuotientObject.pullbackFunctor J A B d f).obj x)) hg)) p =
      x.torsor.sheaf.obj.map
        (eqToHom (congrArg (fun f : Θ.obj t ⟶ Θ.obj t =>
          (Over.map f).obj ((P t).obj (unop W))) hg).symm).op p := by
    intro t W x g hg p
    cases hg
    simp
  have hl : ∀ {V : C} {X Y : Over V} (h : X = Y), (eqToHom h).left =
      eqToHom (congrArg (fun Z : Over V => Z.left) h) := by
    intro V X Y h
    subst h
    rfl
  have hcast₃_lemma : ∀ (t : D) {u : C} (W : (Over t)ᵒᵖ)
      (x : sliceQuotientObjects J A B d u)
      {g g' : Θ.obj t ⟶ u} (hg : g = g')
      (p : ((Φ t).obj ((QuotientObject.pullbackFunctor J A B d g).obj x)).torsor.sheaf.obj.obj W),
      cast (congrArg (fun Z : QuotientObject (K.over t)
          (A'.over t) (B'.over t) ((K.overPullback AddCommGrpCat.{1} t).map d') =>
          Z.torsor.sheaf.obj.obj W)
        (congrArg (fun f : Θ.obj t ⟶ u =>
          (Φ t).obj ((QuotientObject.pullbackFunctor J A B d f).obj x)) hg)) p =
      (ConcreteCategory.hom (x.torsor.sheaf.obj.map
        (eqToHom (congrArg (fun f : Θ.obj t ⟶ u =>
          (Over.map f).obj ((P t).obj (unop W))) hg).symm).op)).toFun p := by
    intro t u W x g g' hg p
    cases hg
    exact (congrArg (fun k => (ConcreteCategory.hom k) p)
      (CategoryTheory.Functor.map_id x.torsor.sheaf.obj _)).symm
  have hEqToHomType_apply0 : ∀ {α β : Type 0} (h : α = β) (x : α),
      (ConcreteCategory.hom (eqToHom h : (α ⟶ β))) x = cast h x := by
    intro α β h x
    subst h
    rfl
  have hEqToHomType_apply1 : ∀ {α β : Type 1} (h : α = β) (x : α),
      (ConcreteCategory.hom (eqToHom h : (α ⟶ β))) x = cast h x := by
    intro α β h x
    subst h
    rfl
  have hEqToHomType_apply2 : ∀ {α β : Type 2} (h : α = β) (x : α),
      (ConcreteCategory.hom (eqToHom h : (α ⟶ β))) x = cast h x := by
    intro α β h x
    subst h
    rfl
  let κ : ∀ {s t : D} (φ : s ⟶ t),
      P s ⋙ Over.map (Θ.map φ) ≅ Over.map φ ⋙ P t := by
    intro s t φ
    refine NatIso.ofComponents
      (fun W => Over.isoMk (Iso.refl (Θ.obj W.left))) ?_
    · intro W W' f
      apply Over.OverMorphism.ext
      cat_disch
  let natIso : ∀ {t s : D} (φ : s ⟶ t),
      QuotientObject.pullbackFunctor J A B d (Θ.map φ) ⋙ Φ s ≅
        Φ t ⋙ QuotientObject.pullbackFunctor K A' B' d' φ := by
    intro t s φ
    refine NatIso.ofComponents (fun x => ?_) (fun {x y} f => ?_)
    · let A_fun : Over s ⥤ Over (Θ.obj t) := P s ⋙ Over.map (Θ.map φ)
      let B_fun : Over s ⥤ Over (Θ.obj t) := Over.map φ ⋙ P t
      let τ : (A_fun.op ⋙ x.torsor.sheaf.obj) ≅
          (B_fun.op ⋙ x.torsor.sheaf.obj) :=
        Functor.isoWhiskerRight (NatIso.op (κ φ)).symm x.torsor.sheaf.obj
      refine asIso { toIso := asIso ⟨⟨τ.hom⟩, ?_⟩, compatible := ?_ }
      · -- map_smul
        intro U g p
        obtain ⟨xg, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over s) U).surjective g
        obtain ⟨gadd, rfl⟩ := Multiplicative.ofAdd.surjective xg
        change A'.obj.obj (op (unop U).left) at gadd
        have haS : ∀ (t : D) (V : (Over t)ᵒᵖ) (x : (A'.over t).obj.obj V),
            (ConcreteCategory.hom ((aS t).hom.app V)) x =
              (ConcreteCategory.hom (a.hom.app (op (unop V).left))) x := by
          intro t V x
          rfl
        have hτ : τ.hom.app U =
            x.torsor.sheaf.obj.map ((κ φ).inv.app U.unop).op := by
          dsimp only [τ]
          simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
            NatIso.op_inv, NatTrans.op_app]
        rw [hτ]
        rw [csaTransportTorsor_smul (F := P s)
          (e := quotientTransportEquiv (P s) (aS s))
          (he := quotientTransportEquiv_natural (P s) (aS s))
          (P := ((QuotientObject.pullbackFunctor J A B d (Θ.map φ)).obj x).torsor)
          (W := U)]
        rw [quotientTransportEquiv_apply]
        rw [haS s U gadd]
        erw [Torsor.pullback_smul (J := J) (A := A) (g := Θ.map φ) (P := x.torsor)
          (W := (P s).obj (unop U))]
        erw [Torsor.pullback_smul (J := K) (A := A') (g := φ)
          (P := ((Φ t).obj x).torsor) (W := unop U)]
        erw [csaTransportTorsor_smul (F := P t)
          (e := quotientTransportEquiv (P t) (aS t))
          (he := quotientTransportEquiv_natural (P t) (aS t))
          (P := x.torsor) (W := op ((Over.map φ).obj (unop U)))]
        erw [quotientTransportEquiv_apply]
        rw [haS t (op ((Over.map φ).obj (unop U))) gadd]
        erw [x.torsor.map_smul]
        erw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
        simp only [Sheaf.over, GrothendieckTopology.overPullback,
          Functor.sheafPushforwardContinuous_obj_obj_map,
          Functor.sheafPushforwardContinuous_obj_obj_obj,
          Functor.comp_obj, toAdd_ofAdd, unop_op]
        simp only [κ, NatIso.ofComponents_inv_app, Quiver.Hom.unop_op,
          Over.isoMk_inv_left, Iso.refl_inv, Over.map_obj_left, Over.forget_map,
          op_id, Functor.map_id, Category.id_comp, Category.comp_id]
        apply (x.torsor.smul_left_injective _).eq_iff.mpr
        apply (abelianSheafToGrpSheafObjEquiv
          (((Over.forget (Θ.obj t)).sheafPushforwardContinuous AddCommGrpCat
            (J.over (Θ.obj t)) J).obj A)
          (op ((P t).obj ((Over.map φ).obj (unop U))))).injective
        congr 1
        change Multiplicative.ofAdd
            ((ConcreteCategory.hom (A.obj.map (𝟙 (Θ.obj (unop U).left)).op))
              ((ConcreteCategory.hom (a.hom.app (op (unop U).left))) gadd)) =
          Multiplicative.ofAdd
            ((ConcreteCategory.hom (a.hom.app (op (unop U).left))) gadd)
        rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id]
        rfl
      · -- compatible
        intro W p
        change ((Φ t ⋙ QuotientObject.pullbackFunctor K A' B' d' φ).obj x).toB W
            (τ.hom.app (op W) p) =
          ((QuotientObject.pullbackFunctor J A B d (Θ.map φ) ⋙ Φ s).obj x).toB W p
        have hτW : τ.hom.app (op W) =
            x.torsor.sheaf.obj.map ((κ φ).inv.app W).op := by
          dsimp only [τ]
          simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
            NatIso.op_inv, NatTrans.op_app]
        rw [hτW]
        have hL : ((QuotientObject.pullbackFunctor J A B d (Θ.map φ) ⋙ Φ s).obj x).toB W p =
            (bS s).inv.app (op W)
              (x.toB ((Over.map (Θ.map φ)).obj ((P s).obj W)) p) := rfl
        have hR : ((Φ t ⋙ QuotientObject.pullbackFunctor K A' B' d' φ).obj x).toB W
              (x.torsor.sheaf.obj.map ((κ φ).inv.app W).op p) =
            (bS t).inv.app (op ((Over.map φ).obj W))
              (x.toB ((P t).obj ((Over.map φ).obj W))
                (x.torsor.sheaf.obj.map ((κ φ).inv.app W).op p)) := rfl
        rw [hL, hR]
        have hbSs : ∀ (y : ((P s).op ⋙ (B.over (Θ.obj s)).obj).obj (op W)),
            (ConcreteCategory.hom ((bS s).inv.app (op W))) y =
              (ConcreteCategory.hom (b.inv.app (op W.left))) y := by
          intro y
          rfl
        have hbSt : ∀ (y : ((P t).op ⋙ (B.over (Θ.obj t)).obj).obj
              (op ((Over.map φ).obj W))),
            (ConcreteCategory.hom ((bS t).inv.app (op ((Over.map φ).obj W)))) y =
              (ConcreteCategory.hom (b.inv.app (op ((Over.map φ).obj W).left))) y := by
          intro y
          rfl
        rw [hbSs, hbSt]
        have hnat := x.toB_natural ((κ φ).inv.app W) p
        erw [Sheaf.over_obj_map_apply_of_left_eq_id B ((κ φ).inv.app W) (by rfl)] at hnat
        erw [hnat]
        simp only [Functor.comp_obj, Over.map_obj_left]
    · -- naturality in object morphisms
      apply QuotientIso.ext
      apply Iso.ext
      apply Sheaf.Torsor.hom_ext
      ext W p
      change (ConcreteCategory.hom (y.torsor.sheaf.obj.map ((κ φ).inv.app W.unop).op))
          ((ConcreteCategory.hom (f.toIso.hom.hom.hom.app
            (op ((P s ⋙ Over.map (Θ.map φ)).obj W.unop)))) p) =
        (ConcreteCategory.hom (f.toIso.hom.hom.hom.app
            (op ((Over.map φ ⋙ P t).obj W.unop))))
          ((ConcreteCategory.hom (x.torsor.sheaf.obj.map ((κ φ).inv.app W.unop).op)) p)
      exact (f.toIso.hom.hom.hom.naturality_apply ((κ φ).inv.app W.unop).op p).symm
  refine ⟨{ app := fun z => (Φ z.as.unop).toCatHom
            naturality := fun {x y} f => Cat.Hom.isoMk (natIso f.as.unop)
            naturality_naturality := ?_
            naturality_id := ?_
            naturality_comp := ?_ }, ?_, ?_⟩
  · intro a b f g η
    have he : f = g := by
      cases f
      cases g
      cases η
      congr
    subst g
    have hh : η = 𝟙 f := Subsingleton.elim _ _
    subst hh
    ext x
    apply QuotientIso.ext
    apply Iso.ext
    ext W p
    rfl
  · intro a
    ext x
    apply QuotientIso.ext
    apply Iso.ext
    ext W p
    simp only [natIso, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, Functor.toCatHom_toFunctor, Cat.Hom₂.id_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp,
      Functor.map_id, Functor.comp_map, Functor.mapIso_hom, Functor.mapIso_inv,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app,
      eqToHom_refl, Category.id_comp, Category.comp_id, asIso_hom,
      QuotientObject.quotientIso_comp_hom, Iso.trans_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.comp_hom,
      QuotientObject.pullbackIdIso_hom_app_sheaf,
      QuotientObject.pullbackFunctor_map_hom,
      Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_obj_obj_map,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app,
      QuotientObject.pullbackFunctor, QuotientObject.pullback]
    rw [QuotientObject.quotientIso_comp_hom]
    dsimp only [CategoryTheory.asIso]
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    dsimp only [Pseudofunctor.comp]
    rw [Functor.toPseudofunctor_mapId]
    rw [PrelaxFunctor.map₂Iso_eqToIso]
    simp only [Iso.trans_hom, eqToIso, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    simp only [Cat.Hom₂.comp_app, Cat.Hom₂.eqToHom_toNatTrans, Cat.eqToHom_app]
    simp only [CategoryTheory.eqToHom_app, Functor.map_comp, eqToHom_map]
    dsimp only [abelianQuotientStack, LocallyDiscrete.mkPseudofunctor, Φ, quotientTransport,
      csaTransportIso, csaTransportHom, csaTransportTorsor]
    simp only [CategoryTheory.pseudofunctorOfIsLocallyDiscrete_mapId,
      CategoryTheory.pseudofunctorOfIsLocallyDiscrete_map,
      CategoryTheory.pseudofunctorOfIsLocallyDiscrete_obj,
      CategoryTheory.Cat.Hom.isoMk_hom, CategoryTheory.Cat.Hom.isoMk_inv,
      CategoryTheory.NatTrans.toCatHom₂_toNatTrans,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
      NatIso.op_inv, NatTrans.op_app,
      QuotientObject.quotientIso_comp_hom,
      QuotientObject.pullbackIdIso_hom_app_sheaf,
      QuotientObject.pullbackFunctor_map_hom,
      Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_obj_obj_map,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app,
      GrothendieckTopology.overMapPullbackId_inv_app_hom_app]
    rw [QuotientObject.quotientIso_comp_hom]
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      hcomp_app_type,
      hEqToHomType_apply0, hEqToHomType_apply1, hEqToHomType_apply2,
      hEqToIsoJ_app_fun, hEqToIsoK_app_fun,
      QuotientObject.pullbackIdIso_hom_app_sheaf,
      Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_obj_obj_map,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app]
    let t := unop a.as
    let U := Θ.obj t
    have hg : Θ.map (𝟙 t) = 𝟙 U := Θ.map_id t
    let h₂ : (Φ t).obj ((QuotientObject.pullbackFunctor J A B d (Θ.map (𝟙 t))).obj x) =
        (Φ t).obj ((QuotientObject.pullbackFunctor J A B d (𝟙 U)).obj x) :=
      congrArg (fun g => (Φ t).obj ((QuotientObject.pullbackFunctor J A B d g).obj x)) hg
    let h₂cast : ((Φ t).obj ((QuotientObject.pullbackFunctor J A B d (Θ.map (𝟙 t))).obj x)).torsor.sheaf.obj.obj W =
        ((Φ t).obj ((QuotientObject.pullbackFunctor J A B d (𝟙 U)).obj x)).torsor.sheaf.obj.obj W :=
      congrArg (fun Z : QuotientObject (K.over t)
          (A'.over t) (B'.over t) ((K.overPullback AddCommGrpCat.{1} t).map d') =>
          Z.torsor.sheaf.obj.obj W) h₂
    rw [hcast_eq_type _ h₂cast p]
    rw [hcast₂_lemma t W x (Θ.map (𝟙 t)) hg p]
    simp only [hmap_comp_fun (F := x.torsor.sheaf.obj)]
    erw [hmap_comp_fun (F := x.torsor.sheaf.obj)]
    apply congrArg (fun k => (ConcreteCategory.hom (x.torsor.sheaf.obj.map k)).toFun p)
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.map_map_left, Over.mapId, Over.isoMk_inv_left,
      Iso.refl_inv, κ, NatIso.ofComponents_inv_app, Quiver.Hom.unop_op,
      Over.map_obj_left, Over.forget_map, Category.id_comp, Category.comp_id]
    simp only [unop_comp, Quiver.Hom.unop_op, Over.comp_left, hl, Over.isoMk_inv_left,
      Iso.refl_inv]
    erw [Category.comp_id, Category.id_comp]
    exact Θ.map_id _
  · intro a b c f g
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    ext x
    apply QuotientIso.ext
    apply Iso.ext
    ext W p
    simp only [natIso, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, Functor.toCatHom_toFunctor, Cat.Hom₂.id_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp,
      Functor.map_id, Functor.comp_map, Functor.mapIso_hom, Functor.mapIso_inv,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app,
      eqToHom_refl, Category.id_comp, Category.comp_id, asIso_hom,
      QuotientObject.quotientIso_comp_hom, Iso.trans_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.comp_hom,
      QuotientObject.pullbackCompIso_hom_app_sheaf,
      QuotientObject.pullbackFunctor_map_hom,
      Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_obj_obj_map,
      GrothendieckTopology.overMapPullbackComp_inv_app_hom_app,
      GrothendieckTopology.overMapPullbackComp_hom_app_hom_app,
      QuotientObject.pullbackFunctor, QuotientObject.pullback]
    rw [QuotientObject.quotientIso_comp_hom]
    dsimp only [CategoryTheory.asIso]
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    dsimp only [Pseudofunctor.comp]
    rw [Functor.toPseudofunctor_mapComp]
    rw [PrelaxFunctor.map₂Iso_eqToIso]
    simp only [Iso.trans_hom, eqToIso, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    simp only [Cat.Hom₂.comp_app, Cat.Hom₂.eqToHom_toNatTrans, Cat.eqToHom_app]
    simp only [CategoryTheory.eqToHom_app, Functor.map_comp, eqToHom_map]
    dsimp only [abelianQuotientStack, LocallyDiscrete.mkPseudofunctor, Φ, quotientTransport,
      csaTransportIso, csaTransportHom, csaTransportTorsor]
    simp only [CategoryTheory.pseudofunctorOfIsLocallyDiscrete_mapId,
      CategoryTheory.pseudofunctorOfIsLocallyDiscrete_mapComp,
      CategoryTheory.pseudofunctorOfIsLocallyDiscrete_map,
      CategoryTheory.pseudofunctorOfIsLocallyDiscrete_obj,
      CategoryTheory.Cat.Hom.isoMk_hom, CategoryTheory.Cat.Hom.isoMk_inv,
      CategoryTheory.NatTrans.toCatHom₂_toNatTrans,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
      NatIso.op_inv, NatTrans.op_app,
      QuotientObject.quotientIso_comp_hom,
      QuotientObject.pullbackCompIso_hom_app_sheaf,
      QuotientObject.pullbackFunctor_map_hom,
      Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_obj_obj_map,
      GrothendieckTopology.overMapPullbackComp_inv_app_hom_app,
      GrothendieckTopology.overMapPullbackComp_hom_app_hom_app]
    repeat rw [QuotientObject.quotientIso_comp_hom]
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      hcomp_app_type,
      hEqToHomType_apply0, hEqToHomType_apply1, hEqToHomType_apply2,
      hEqToIsoJ_app_fun, hEqToIsoK_app_fun,
      QuotientObject.pullbackCompIso_hom_app_sheaf,
      Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_obj_obj_map,
      GrothendieckTopology.overMapPullbackComp_inv_app_hom_app,
      GrothendieckTopology.overMapPullbackComp_hom_app_hom_app]
    let c₀ := unop c.as
    let W₀ := unop W
    let T := x.torsor.sheaf.obj
    have hg : Θ.map (g.unop ≫ f.unop) = Θ.map g.unop ≫ Θ.map f.unop := Θ.map_comp _ _
    change (ConcreteCategory.hom
          (T.map ((P (unop a.as)).map ((Over.mapComp g.unop f.unop).inv.app W₀)).op)).toFun
        ((ConcreteCategory.hom (T.map ((κ (g.unop ≫ f.unop)).inv.app W₀).op)).toFun p) =
      (ConcreteCategory.hom
          (T.map ((κ f.unop).inv.app ((Over.map g.unop).obj W₀)).op)).toFun
        ((ConcreteCategory.hom
            (T.map ((Over.map (Θ.map f.unop)).map ((κ g.unop).inv.app W₀)).op)).toFun
          ((ConcreteCategory.hom
              (T.map ((Over.mapComp (Θ.map g.unop) (Θ.map f.unop)).inv.app
                ((P c₀).obj W₀)).op)).toFun
            (cast (congrArg (fun Z : QuotientObject (K.over c₀)
                (A'.over c₀) (B'.over c₀) ((K.overPullback AddCommGrpCat.{1} c₀).map d') =>
                Z.torsor.sheaf.obj.obj W)
              (congrArg (fun k : Θ.obj c₀ ⟶ Θ.obj (unop a.as) =>
                (Φ c₀).obj ((QuotientObject.pullbackFunctor J A B d k).obj x)) hg)) p)))
    refine Eq.trans ?_ (congrArg (fun q => (ConcreteCategory.hom
          (T.map ((κ f.unop).inv.app ((Over.map g.unop).obj W₀)).op)).toFun
        ((ConcreteCategory.hom
            (T.map ((Over.map (Θ.map f.unop)).map ((κ g.unop).inv.app W₀)).op)).toFun
          ((ConcreteCategory.hom
              (T.map ((Over.mapComp (Θ.map g.unop) (Θ.map f.unop)).inv.app
                ((P c₀).obj W₀)).op)).toFun q))) (hcast₃_lemma c₀ W x hg p)).symm
    refine (hmap_comp_fun T _ _ p).trans (Eq.trans ?_ ((congrArg (fun q => (ConcreteCategory.hom
          (T.map ((κ f.unop).inv.app ((Over.map g.unop).obj W₀)).op)).toFun
        ((ConcreteCategory.hom
            (T.map ((Over.map (Θ.map f.unop)).map ((κ g.unop).inv.app W₀)).op)).toFun q))
          (hmap_comp_fun T _ _ p)).trans ((congrArg (fun q => (ConcreteCategory.hom
          (T.map ((κ f.unop).inv.app ((Over.map g.unop).obj W₀)).op)).toFun q)
            (hmap_comp_fun T _ _ p)).trans (hmap_comp_fun T _ _ p))).symm)
    refine congrArg (fun k => (ConcreteCategory.hom (T.map k)).toFun p) ?_
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    refine Eq.trans (b := 𝟙 (Θ.obj W₀.left)) ?_ (Eq.symm ?_)
    · change Θ.map (𝟙 W₀.left) ≫ 𝟙 (Θ.obj W₀.left) = 𝟙 _
      rw [Category.comp_id]
      exact Θ.map_id _
    · change 𝟙 (Θ.obj W₀.left) ≫ 𝟙 (Θ.obj W₀.left) ≫ 𝟙 (Θ.obj W₀.left) ≫
        (eqToHom (congrArg (fun k : Θ.obj c₀ ⟶ Θ.obj (unop a.as) =>
          (Over.map k).obj ((P c₀).obj W₀)) hg).symm).left = 𝟙 _
      rw [hl, Category.id_comp, Category.id_comp, Category.id_comp]
      rfl
  · intro V
    exact hΦequiv V
  · intro t x W p y
    exact ⟨p, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the abelian quotient stack `[B/A]` along an equivalence of sites `Θ`,
from the site `(C,J)` to `(D,K) = (Θ.inducedTopology J)`. -/
theorem csa_siteTransport1 {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{0} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (Θ : D ⥤ C) [Θ.IsEquivalence]
    (hK : Θ.inducedTopology J = K) {A B : Sheaf J AddCommGrpCat.{1}} (d : A ⟶ B)
    {A' B' : Sheaf K AddCommGrpCat.{1}} (d' : A' ⟶ B')
    (a : A'.obj ≅ Θ.op ⋙ A.obj) (b : B'.obj ≅ Θ.op ⋙ B.obj)
    (h : d'.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft Θ.op d.hom) :
    ∃ η : Θ.op.toPseudofunctor.comp (abelianQuotientStack J A B d) ⟶
        abelianQuotientStack K A' B' d',
      ∀ V : D, (η.app ⟨op V⟩).toFunctor.IsEquivalence := by
  obtain ⟨η, he, _⟩ := csa_siteTransportWithComponent Θ hK d d' a b h
  exact ⟨η, he⟩

end HodgeAtoms.Stack
