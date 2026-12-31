module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_theta
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.cat_deconv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- In `Cat`, the right unitor followed by the inverse left unitor of a 1-morphism `F` equals
the corresponding functor unitor isomorphism packaged via `Cat.Hom.isoMk`. -/
public theorem cat_unitor_iso_eq {C D : Cat.{v', u'}} (F : C ⟶ D) :
    Bicategory.rightUnitor F ≪≫ (Bicategory.leftUnitor F).symm =
      Cat.Hom.isoMk (Functor.rightUnitor F.toFunctor ≪≫ (Functor.leftUnitor F.toFunctor).symm) := by
  apply Iso.ext
  ext x
  simp

/-- The restriction comparison of forward slice transport along `g : W₀ ⟶ V` over `U`, read
off the naturality isomorphism of the quotient stack slice restriction through
`abelianQuotientStackSliceRestriction_app_toFunctor`. -/
public noncomputable def sliceNatOver {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {V W₀ : Over U} (g : W₀ ⟶ V) :
    QuotientObject.pullbackFunctor J A B d g.left ⋙ fwdFunctor J A B d U W₀ ≅
      fwdFunctor J A B d U V ⋙ QuotientObject.pullbackFunctor (J.over U) (A.over U) (B.over U)
        ((J.overPullback AddCommGrpCat U).map d) g :=
  catDeconj _ _
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V))
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U W₀))
    ((abelianQuotientStackSliceRestriction J A B d U).naturality g.op.toLoc)

/-- The naturality of the slice restriction, conjugated by the component identifications to
the `sliceNatOver` comparison. -/
public theorem sliceNatOver_naturality_spec {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {V W₀ : Over U} (g : W₀ ⟶ V) :
    (abelianQuotientStackSliceRestriction J A B d U).naturality g.op.toLoc =
      eqToIso (congrArg (fun F => ((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J A B d)).map g.op.toLoc ≫ F)
        (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U W₀))) ≪≫
      Cat.Hom.isoMk (sliceNatOver J U A B d g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d)).map g.op.toLoc)
        (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V)).symm) :=
  catDeconj_spec _ _ _ _ ((abelianQuotientStackSliceRestriction J A B d U).naturality g.op.toLoc)

/-- The comparison `sliceNatOver` is the identity on underlying torsor sections, read through
forward transport. -/
public theorem sliceNatOver_hom_apply {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {V W₀ : Over U} (g : W₀ ⟶ V)
    (x : sliceQuotientObjects J A B d V.left) (T : Over W₀)
    (q : ((fwdFunctor J A B d U W₀).obj
      ((QuotientObject.pullbackFunctor J A B d g.left).obj x)).torsor.sheaf.obj.obj (op T)) :
    fwdSection J A B d U V x ((Over.map g).obj T)
        (((sliceNatOver J U A B d g).hom.app x).toIso.hom.hom.hom.app (op T) q) =
      fwdSection J A B d U W₀ ((QuotientObject.pullbackFunctor J A B d g.left).obj x) T q := by
  refine Eq.trans ?_ (abelianQuotientStackSliceRestriction_naturality_hom_apply J A B d U g x T q)
  refine congrArg (fwdSection J A B d U V x ((Over.map g).obj T)) ?_
  rw [show sliceNatOver J U A B d g = catDeconj _ _
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V))
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U W₀))
      ((abelianQuotientStackSliceRestriction J A B d U).naturality g.op.toLoc) from rfl]
  erw [catDeconj_hom_app, ContractedProduct.comp_eval, ContractedProduct.comp_eval,
    quotient_eqToHom_apply, quotient_eqToHom_apply]
  rfl

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Pasted modification square for four successive factors against one direct factor:
if the pointwise square commutes, the conjugated modification commutes. -/
public theorem pasted_modification_square_four_one {B : Type*} [Category B]
    {X Y0 Y1 Y2 Z : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
    (T0 : X ⟶ Y0) (T1 : Y0 ⟶ Y1) (T2 : Y1 ⟶ Y2) (T3 : Y2 ⟶ Z) (D : X ⟶ Z)
    {a b : LocallyDiscrete B} (f : a ⟶ b)
    {P0a : X.obj a ⥤ Y0.obj a} {P0b : X.obj b ⥤ Y0.obj b}
    {P1a : Y0.obj a ⥤ Y1.obj a} {P1b : Y0.obj b ⥤ Y1.obj b}
    {P2a : Y1.obj a ⥤ Y2.obj a} {P2b : Y1.obj b ⥤ Y2.obj b}
    {P3a : Y2.obj a ⥤ Z.obj a} {P3b : Y2.obj b ⥤ Z.obj b}
    {Qa : X.obj a ⥤ Z.obj a} {Qb : X.obj b ⥤ Z.obj b}
    (hP0a : T0.app a = P0a.toCatHom) (hP0b : T0.app b = P0b.toCatHom)
    (hP1a : T1.app a = P1a.toCatHom) (hP1b : T1.app b = P1b.toCatHom)
    (hP2a : T2.app a = P2a.toCatHom) (hP2b : T2.app b = P2b.toCatHom)
    (hP3a : T3.app a = P3a.toCatHom) (hP3b : T3.app b = P3b.toCatHom)
    (hQa : D.app a = Qa.toCatHom) (hQb : D.app b = Qb.toCatHom)
    (α0 : (X.map f).toFunctor ⋙ P0b ≅ P0a ⋙ (Y0.map f).toFunctor)
    (α1 : (Y0.map f).toFunctor ⋙ P1b ≅ P1a ⋙ (Y1.map f).toFunctor)
    (α2 : (Y1.map f).toFunctor ⋙ P2b ≅ P2a ⋙ (Y2.map f).toFunctor)
    (α3 : (Y2.map f).toFunctor ⋙ P3b ≅ P3a ⋙ (Z.map f).toFunctor)
    (αD : (X.map f).toFunctor ⋙ Qb ≅ Qa ⋙ (Z.map f).toFunctor)
    (hα0 : T0.naturality f = eqToIso (congrArg (fun F => X.map f ≫ F) hP0b) ≪≫
      Cat.Hom.isoMk α0 ≪≫ eqToIso (congrArg (fun F => F ≫ Y0.map f) hP0a.symm))
    (hα1 : T1.naturality f = eqToIso (congrArg (fun F => Y0.map f ≫ F) hP1b) ≪≫
      Cat.Hom.isoMk α1 ≪≫ eqToIso (congrArg (fun F => F ≫ Y1.map f) hP1a.symm))
    (hα2 : T2.naturality f = eqToIso (congrArg (fun F => Y1.map f ≫ F) hP2b) ≪≫
      Cat.Hom.isoMk α2 ≪≫ eqToIso (congrArg (fun F => F ≫ Y2.map f) hP2a.symm))
    (hα3 : T3.naturality f = eqToIso (congrArg (fun F => Y2.map f ≫ F) hP3b) ≪≫
      Cat.Hom.isoMk α3 ≪≫ eqToIso (congrArg (fun F => F ≫ Z.map f) hP3a.symm))
    (hαD : D.naturality f = eqToIso (congrArg (fun F => X.map f ≫ F) hQb) ≪≫
      Cat.Hom.isoMk αD ≪≫ eqToIso (congrArg (fun F => F ≫ Z.map f) hQa.symm))
    (θa : P0a ⋙ P1a ⋙ P2a ⋙ P3a ≅ Qa) (θb : P0b ⋙ P1b ⋙ P2b ⋙ P3b ≅ Qb)
    (hsq : ∀ x : X.obj a,
      (P1b ⋙ P2b ⋙ P3b).map (α0.hom.app x) ≫
      (P2b ⋙ P3b).map (α1.hom.app (P0a.obj x)) ≫
      P3b.map (α2.hom.app ((P0a ⋙ P1a).obj x)) ≫
      α3.hom.app ((P0a ⋙ P1a ⋙ P2a).obj x) ≫
      (Z.map f).toFunctor.map (θa.hom.app x) =
      θb.hom.app ((X.map f).toFunctor.obj x) ≫ αD.hom.app x) :
    Bicategory.whiskerLeft (X.map f)
        (eqToHom (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hP0b hP1b) hP2b) hP3b) ≫
          (Cat.Hom.isoMk θb).hom ≫ eqToHom hQb.symm) ≫
      (D.naturality f).hom =
    ((((T0 ≫ T1) ≫ T2) ≫ T3).naturality f).hom ≫ Bicategory.whiskerRight
      (eqToHom (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hP0a hP1a) hP2a) hP3a) ≫
        (Cat.Hom.isoMk θa).hom ≫ eqToHom hQa.symm) (Z.map f) := by
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, hα0, hα1, hα2, hα3, hαD]
  erw [vcomp_naturality_conj (X.map f).toFunctor (Y0.map f).toFunctor (Y1.map f).toFunctor
      hP0a hP0b hP1a hP1b α0 α1,
    vcomp_naturality_conj (X.map f).toFunctor (Y1.map f).toFunctor (Y2.map f).toFunctor
      (congrArg₂ (· ≫ ·) hP0a hP1a) (congrArg₂ (· ≫ ·) hP0b hP1b) hP2a hP2b _ α2,
    vcomp_naturality_conj (X.map f).toFunctor (Y2.map f).toFunctor (Z.map f).toFunctor
      (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hP0a hP1a) hP2a)
      (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hP0b hP1b) hP2b) hP3a hP3b _ α3]
  refine naturality_eqToHom_conj (X.map f).toFunctor (Z.map f).toFunctor
    (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hP0a hP1a) hP2a) hP3a) hQa
    (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hP0b hP1b) hP2b) hP3b) hQb
    _ αD θa.hom θb.hom ?_
  ext x
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.map_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hsq x

/-- The pointwise pasted square for successive versus direct restriction: transporting through the
four restriction comparisons followed by `θ T` equals `θ W₀` followed by the direct comparison. -/
public theorem quotientPicard_overmapComposite_generator_square
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (θ : ∀ T : Over V, compSuccThree J f d T ≅ compFwdV J d T)
    (hθ : ∀ (T : Over V) (x : compSrcQuot J d T) (W : Over T)
        (q : ((compSuccTwo J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ T).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((compSuccTwo J f d T).obj x).torsor.toMap (compToMapC J f d T)).hom.app (op W) q) =
          fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f
                ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
                ((compFwdU J f d T).obj x) W q)))
    {T W₀ : Over V} (g : W₀ ⟶ T) (x : compSrcQuot J d T) :
    (compSuccThree J f d W₀).map
        ((Functor.rightUnitor (QuotientObject.pullbackFunctor J d.left d.right d.hom g.left) ≪≫
          (Functor.leftUnitor (QuotientObject.pullbackFunctor J d.left d.right d.hom g.left)).symm).hom.app x) ≫
      (compOvermap J f d W₀ ⋙ compPushC J f d W₀).map
        ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x) ≫
      (compPushC J f d W₀).map
        ((overmapNat J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).hom.app
          ((compFwdU J f d T).obj x)) ≫
      ((QuotientObject.restrictionPullbackComparison (compCanonIso J f d).left
        (compCanonIso J f d).right (compCanonIso J f d).w.symm g).hom.app
        ((compSuccTwo J f d T).obj x)) ≫
      (QuotientObject.pullbackFunctor (J.over V)
        ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} V).map d.hom) g).map ((θ T).hom.app x) =
    (θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) ≫
      (sliceNatOver J V d.left d.right d.hom g).hom.app x := by
  have hα0 :
      (Functor.rightUnitor (QuotientObject.pullbackFunctor J d.left d.right d.hom g.left) ≪≫
        (Functor.leftUnitor (QuotientObject.pullbackFunctor J d.left d.right d.hom g.left)).symm).hom.app x =
      𝟙 ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) := by
    simp [Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app]
  rw [hα0]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ q
  apply Function.LeftInverse.injective (fwdOfSection_fwdSection J d.left d.right d.hom V T x
    ((Over.map g).obj W))
  let q1 := ((compOvermap J f d W₀).map
    ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x)).toIso.hom.hom.hom.app
    (op W) q
  let q2 := ((overmapNat J f
    ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
    ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
    ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).hom.app
    ((compFwdU J f d T).obj x)).toIso.hom.hom.hom.app (op W) q1
  have hcar1 :
      ((compOvermap J f d W₀ ⋙ compPushC J f d W₀).map
        ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x)).toIso.hom.hom.hom.app
        (op W)
        ((((compSuccTwo J f d W₀).obj
          ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
            (compToMapC J f d W₀)).hom.app (op W) q) =
      (((compOvermap J f d W₀).obj
        ((QuotientObject.pullbackFunctor (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) ((Over.map f).map g)).obj
          ((compFwdU J f d T).obj x))).torsor.toMap (compToMapC J f d W₀)).hom.app (op W) q1 :=
    congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over V).overPullback AddCommGrpCat.{w} W₀).map (compCanonIso J f d).left)
        ((compOvermap J f d W₀).map
          ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x)))) q
  have hcar2 :
      ((compPushC J f d W₀).map
        ((overmapNat J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).hom.app
          ((compFwdU J f d T).obj x))).toIso.hom.hom.hom.app (op W)
        ((((compOvermap J f d W₀).obj
          ((QuotientObject.pullbackFunctor (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) ((Over.map f).map g)).obj
            ((compFwdU J f d T).obj x))).torsor.toMap (compToMapC J f d W₀)).hom.app (op W) q1) =
      (((QuotientObject.pullbackFunctor (J.over V)
        (compPullVU J f d).left (compPullVU J f d).right (compPullVU J f d).hom g).obj
        ((compSuccTwo J f d T).obj x)).torsor.toMap (compToMapC J f d W₀)).hom.app (op W) q2 :=
    congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over V).overPullback AddCommGrpCat.{w} W₀).map (compCanonIso J f d).left)
        ((overmapNat J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).hom.app
          ((compFwdU J f d T).obj x)))) q1
  have hres :
      ((QuotientObject.restrictionPullbackComparison (compCanonIso J f d).left
        (compCanonIso J f d).right (compCanonIso J f d).w.symm g).hom.app
        ((compSuccTwo J f d T).obj x)).toIso.hom.hom.hom.app (op W)
        ((((QuotientObject.pullbackFunctor (J.over V)
          (compPullVU J f d).left (compPullVU J f d).right (compPullVU J f d).hom g).obj
          ((compSuccTwo J f d T).obj x)).torsor.toMap (compToMapC J f d W₀)).hom.app (op W) q2) =
      (((compSuccTwo J f d T).obj x).torsor.toMap (compToMapC J f d T)).hom.app
        (op ((Over.map g).obj W)) q2 :=
    congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientObject.restrictionComparisonComponent_toMap (compCanonIso J f d).left
        (compCanonIso J f d).right (compCanonIso J f d).w.symm g
        ((compSuccTwo J f d T).obj x))) q2
  have hsec_q2 :
      overmapSection J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
        ((compFwdU J f d T).obj x) ((Over.map g).obj W) q2 =
      ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x).toIso.hom.hom.hom.app
        (op ((overMapSliceForward f W₀).obj W))
        (overmapSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) W₀
          ((compFwdU J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) W q) := by
    refine (overmapNat_hom_apply J f
      ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
      ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g
      ((compFwdU J f d T).obj x) W q1).trans ?_
    have hq :
        overmapOfSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) W₀
          ((compFwdU J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) W
          (overmapSection J f
            ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) W₀
            ((compFwdU J f d W₀).obj
              ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) W q) = q :=
      overmapOfSection_overmapSection J f _ _ _ W₀ _ W q
    have hmap := overmapFunctor_map_app J f
      ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
      ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom) W₀
      ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x) W
      (overmapSection J f _ _ _ W₀ _ W q)
    refine (congrArg (overmapSection J f _ _ _ W₀ _ W) ?_).trans
      (overmapSection_overmapOfSection J f _ _ _ W₀ _ W _)
    exact (congrArg
      (((compOvermap J f d W₀).map
        ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x)).toIso.hom.hom.hom.app
        (op W)) hq.symm).trans hmap
  have hLHS :
      fwdSection J d.left d.right d.hom V T x ((Over.map g).obj W)
        (((compOvermap J f d W₀ ⋙ compPushC J f d W₀).map
          ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x) ≫
        (compPushC J f d W₀).map
          ((overmapNat J f
            ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).hom.app
            ((compFwdU J f d T).obj x)) ≫
        ((QuotientObject.restrictionPullbackComparison (compCanonIso J f d).left
          (compCanonIso J f d).right (compCanonIso J f d).w.symm g).hom.app
          ((compSuccTwo J f d T).obj x)) ≫
        (QuotientObject.pullbackFunctor (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) g).map ((θ T).hom.app x)).toIso.hom.hom.hom.app
          (op W)
          ((((compSuccTwo J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
              (compToMapC J f d W₀)).hom.app (op W) q)) =
      fwdSection J d.left d.right d.hom U (Over.mk (W₀.hom ≫ f))
        ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)
        ((overMapSliceForward f W₀).obj W)
        (overmapSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) W₀
          ((compFwdU J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) W q) := by
    change fwdSection J d.left d.right d.hom V T x ((Over.map g).obj W)
      (((QuotientObject.pullbackFunctor (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) g).map ((θ T).hom.app x)).toIso.hom.hom.hom.app (op W)
        (((QuotientObject.restrictionPullbackComparison (compCanonIso J f d).left
            (compCanonIso J f d).right (compCanonIso J f d).w.symm g).hom.app
            ((compSuccTwo J f d T).obj x)).toIso.hom.hom.hom.app (op W)
          (((compPushC J f d W₀).map
              ((overmapNat J f
                ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).hom.app
                ((compFwdU J f d T).obj x))).toIso.hom.hom.hom.app (op W)
            (((compOvermap J f d W₀ ⋙ compPushC J f d W₀).map
                ((sliceNatOver J U d.left d.right d.hom ((Over.map f).map g)).hom.app x)).toIso.hom.hom.hom.app (op W)
              ((((compSuccTwo J f d W₀).obj
                ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
                  (compToMapC J f d W₀)).hom.app (op W) q))))) = _
    rw [hcar1, hcar2, hres]
    change fwdSection J d.left d.right d.hom V T x ((Over.map g).obj W)
      (((θ T).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj W))
        ((((compSuccTwo J f d T).obj x).torsor.toMap (compToMapC J f d T)).hom.app
          (op ((Over.map g).obj W)) q2)) = _
    rw [hθ T x ((Over.map g).obj W) q2]
    refine (fwdSection_fwdOfSection J d.left d.right d.hom V T x ((Over.map g).obj W) _).trans ?_
    rw [hsec_q2]
    exact sliceNatOver_hom_apply J U d.left d.right d.hom ((Over.map f).map g) x
      ((overMapSliceForward f W₀).obj W) _
  have hRHS :
      fwdSection J d.left d.right d.hom V T x ((Over.map g).obj W)
        ((((θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) ≫
          (sliceNatOver J V d.left d.right d.hom g).hom.app x).toIso.hom.hom.hom.app (op W)
          ((((compSuccTwo J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
              (compToMapC J f d W₀)).hom.app (op W) q))) =
      fwdSection J d.left d.right d.hom U (Over.mk (W₀.hom ≫ f))
        ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)
        ((overMapSliceForward f W₀).obj W)
        (overmapSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) W₀
          ((compFwdU J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) W q) := by
    change fwdSection J d.left d.right d.hom V T x ((Over.map g).obj W)
      (((sliceNatOver J V d.left d.right d.hom g).hom.app x).toIso.hom.hom.hom.app (op W)
        (((θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).toIso.hom.hom.hom.app (op W)
          ((((compSuccTwo J f d W₀).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
              (compToMapC J f d W₀)).hom.app (op W) q))) = _
    rw [sliceNatOver_hom_apply J V d.left d.right d.hom g x W,
      hθ W₀ ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) W q]
    exact fwdSection_fwdOfSection J d.left d.right d.hom V W₀
      ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) W _
  exact hLHS.trans hRHS.symm

end HodgeAtoms.Stack
