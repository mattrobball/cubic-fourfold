module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_theta
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.cat_deconv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison.api

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

open scoped Pseudofunctor.StrongTrans in
/-- Abstract out the `MonoidalStackMorphism` witnessing `IsAdditiveQuotientPushforward` so callers
never unfold `Classical.choose (exists_joint_monoidal_assignment ...)`. -/
public theorem isAdditiveQuotientPushforward_exists_trans
    {C' : Type u} [Category.{v} C'] (J' : GrothendieckTopology C')
    [∀ X : C', HasWeakSheafify (J'.over X) (Type w)]
    [∀ X : C', (J'.over X).WEqualsLocallyBijective (Type w)]
    {x y : Arrow (Sheaf J' AddCommGrpCat.{w})} (sq : x ⟶ y)
    {p : (PicardStackDiagram.ofArrow J' x).Hom (PicardStackDiagram.ofArrow J' y)
      (quotientPicardRestriction J' x) (quotientPicardRestriction J' y)}
    (hp : IsAdditiveQuotientPushforward J' sq p) :
    ∃ F : QuotientObject.MonoidalStackMorphism J' x.left x.right y.left y.right x.hom y.hom
      (fun U => quotientPicardMonoidal J' x ⟨op U⟩)
      (fun U => quotientPicardMonoidal J' y ⟨op U⟩)
      (fun U => quotientPicardSymmetric J' x ⟨op U⟩)
      (fun U => quotientPicardSymmetric J' y ⟨op U⟩),
      p.toStrongTrans = F.trans sq.left sq.right sq.w.symm :=
  ⟨_, hp.1⟩

open scoped Pseudofunctor.StrongTrans in
/-- Naturality conjugation for any strong transformation equal to `F.trans` of an abstract
`MonoidalStackMorphism` `F`. Keeping `F` abstract avoids unfolding `exists_joint_monoidal_assignment`. -/
private theorem trans_naturality_conj
    {C' : Type u} [Category.{v} C'] (J' : GrothendieckTopology C')
    [∀ X : C', HasWeakSheafify (J'.over X) (Type w)]
    [∀ X : C', (J'.over X).WEqualsLocallyBijective (Type w)]
    {x y : Arrow (Sheaf J' AddCommGrpCat.{w})} (sq : x ⟶ y)
    (F : QuotientObject.MonoidalStackMorphism J' x.left x.right y.left y.right x.hom y.hom
      (fun U => quotientPicardMonoidal J' x ⟨op U⟩)
      (fun U => quotientPicardMonoidal J' y ⟨op U⟩)
      (fun U => quotientPicardSymmetric J' x ⟨op U⟩)
      (fun U => quotientPicardSymmetric J' y ⟨op U⟩))
    {τ : abelianQuotientStack J' x.left x.right x.hom ⟶
      abelianQuotientStack J' y.left y.right y.hom}
    (hτ : τ = F.trans sq.left sq.right sq.w.symm)
    (hTU : ∀ V' : C', τ.app ⟨op V'⟩ =
      (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V').toCatHom)
    {T W₀ : C'} (g : W₀ ⟶ T) :
    τ.naturality g.op.toLoc =
      eqToIso (congrArg (fun G => (abelianQuotientStack J' x.left x.right x.hom).map g.op.toLoc ≫ G)
        (hTU W₀)) ≪≫
      Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm g) ≪≫
      eqToIso (congrArg (fun G => G ≫ (abelianQuotientStack J' y.left y.right y.hom).map g.op.toLoc)
        (hTU T).symm) :=
  naturality_conj_of_eq hτ g.op.toLoc (hTU T) (hTU W₀)
    (F.trans_app sq.left sq.right sq.w.symm T)
    (F.trans_app sq.left sq.right sq.w.symm W₀)
    (QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm g)
    (F.trans_naturality sq.left sq.right sq.w.symm g)

open scoped Pseudofunctor.StrongTrans in
/-- Naturality conjugation for any raw strong transformation equal to
`abelianQuotientStackSliceRestriction`, avoiding any `PicardStackDiagram` unification. -/
private theorem sliceRestriction_naturality_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ Y : Over U, HasWeakSheafify ((J.over U).over Y) (Type w)]
    [∀ Y : Over U, ((J.over U).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {τ : (Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom) ⟶
      abelianQuotientStack (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)}
    (hτ : τ = abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (hS : ∀ V' : Over U, τ.app ⟨op V'⟩ = (fwdFunctor J d.left d.right d.hom U V').toCatHom)
    {T W₀ : Over U} (g : W₀ ⟶ T) :
    τ.naturality g.op.toLoc =
      eqToIso (congrArg (fun F => ((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).map g.op.toLoc ≫ F) (hS W₀)) ≪≫
      Cat.Hom.isoMk (sliceNatOver J U d.left d.right d.hom g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map g.op.toLoc)
        (hS T).symm) :=
  naturality_conj_of_eq hτ g.op.toLoc (hS T) (hS W₀)
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U T))
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U W₀))
    (sliceNatOver J U d.left d.right d.hom g)
    (sliceNatOver_naturality_spec J U d.left d.right d.hom g)

open scoped Pseudofunctor.StrongTrans in
/-- Naturality conjugation for any raw strong transformation equal to
`abelianQuotientStackOverMapRestriction`, avoiding any `PicardStackDiagram` unification. -/
private theorem overmapRestriction_naturality_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {τ : (Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) x.left x.right x.hom) ⟶
      abelianQuotientStack (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj x.left)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj x.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map x.hom)}
    (hτ : τ = abelianQuotientStackOverMapRestriction J f x.left x.right x.hom)
    (hS : ∀ V' : Over V, τ.app ⟨op V'⟩ = (overmapFunctor J f x.left x.right x.hom V').toCatHom)
    {T W₀ : Over V} (g : W₀ ⟶ T) :
    τ.naturality g.op.toLoc =
      eqToIso (congrArg (fun F => ((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) x.left x.right x.hom)).map g.op.toLoc ≫ F) (hS W₀)) ≪≫
      Cat.Hom.isoMk (overmapNat J f x.left x.right x.hom g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj x.left)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj x.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map x.hom)).map g.op.toLoc)
        (hS T).symm) :=
  naturality_conj_of_eq hτ g.op.toLoc (hS T) (hS W₀)
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f x.left x.right x.hom T))
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f x.left x.right x.hom W₀))
    (overmapNat J f x.left x.right x.hom g)
    (overmapNat_naturality_spec J f x.left x.right x.hom g)

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Specialization of `pasted_modification_square_four_one` to raw pseudofunctors starting with a
reindexing comparison `T0` whose components are `𝟭`, so `P0 = 𝟭` reduces without touching any
`MonoidalCategory` or `PicardStackDiagram` fields. -/
private theorem pasted_modification_square_reindex_three_one
    {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B'']
    (k : B' ⥤ B) (l : B'' ⥤ B')
    {P : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
    {Y1 Y2 Z : Pseudofunctor (LocallyDiscrete B'') Cat.{v', u'}}
    (T0 : (l ⋙ k).toPseudofunctor.comp P ⟶ l.toPseudofunctor.comp (k.toPseudofunctor.comp P))
    (T1 : l.toPseudofunctor.comp (k.toPseudofunctor.comp P) ⟶ Y1)
    (T2 : Y1 ⟶ Y2) (T3 : Y2 ⟶ Z)
    (D : (l ⋙ k).toPseudofunctor.comp P ⟶ Z)
    {a b : LocallyDiscrete B''} (f : a ⟶ b)
    {P1a : (l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).obj a ⥤ Y1.obj a}
    {P1b : (l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).obj b ⥤ Y1.obj b}
    {P2a : Y1.obj a ⥤ Y2.obj a} {P2b : Y1.obj b ⥤ Y2.obj b}
    {P3a : Y2.obj a ⥤ Z.obj a} {P3b : Y2.obj b ⥤ Z.obj b}
    {Qa : ((l ⋙ k).toPseudofunctor.comp P).obj a ⥤ Z.obj a}
    {Qb : ((l ⋙ k).toPseudofunctor.comp P).obj b ⥤ Z.obj b}
    (hP0a : T0.app a = (𝟭 (((l ⋙ k).toPseudofunctor.comp P).obj a)).toCatHom)
    (hP0b : T0.app b = (𝟭 (((l ⋙ k).toPseudofunctor.comp P).obj b)).toCatHom)
    (hP1a : T1.app a = P1a.toCatHom) (hP1b : T1.app b = P1b.toCatHom)
    (hP2a : T2.app a = P2a.toCatHom) (hP2b : T2.app b = P2b.toCatHom)
    (hP3a : T3.app a = P3a.toCatHom) (hP3b : T3.app b = P3b.toCatHom)
    (hQa : D.app a = Qa.toCatHom) (hQb : D.app b = Qb.toCatHom)
    (hFa : ((T0.app a ≫ T1.app a) ≫ T2.app a) ≫ T3.app a = (P1a ⋙ P2a ⋙ P3a).toCatHom)
    (hFb : ((T0.app b ≫ T1.app b) ≫ T2.app b) ≫ T3.app b = (P1b ⋙ P2b ⋙ P3b).toCatHom)
    (α1 : ((l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).map f).toFunctor ⋙ P1b ≅
      P1a ⋙ (Y1.map f).toFunctor)
    (α2 : (Y1.map f).toFunctor ⋙ P2b ≅ P2a ⋙ (Y2.map f).toFunctor)
    (α3 : (Y2.map f).toFunctor ⋙ P3b ≅ P3a ⋙ (Z.map f).toFunctor)
    (αD : (((l ⋙ k).toPseudofunctor.comp P).map f).toFunctor ⋙ Qb ≅ Qa ⋙ (Z.map f).toFunctor)
    (hα0 : T0.naturality f =
      eqToIso (congrArg (fun F => ((l ⋙ k).toPseudofunctor.comp P).map f ≫ F) hP0b) ≪≫
      (Bicategory.rightUnitor (((l ⋙ k).toPseudofunctor.comp P).map f) ≪≫
        (Bicategory.leftUnitor ((l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).map f)).symm) ≪≫
      eqToIso (congrArg (fun F => F ≫ (l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).map f)
        hP0a.symm))
    (hα1 : T1.naturality f =
      eqToIso (congrArg (fun F => (l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).map f ≫ F)
        hP1b) ≪≫
      Cat.Hom.isoMk α1 ≪≫ eqToIso (congrArg (fun F => F ≫ Y1.map f) hP1a.symm))
    (hα2 : T2.naturality f =
      eqToIso (congrArg (fun F => Y1.map f ≫ F) hP2b) ≪≫
      Cat.Hom.isoMk α2 ≪≫ eqToIso (congrArg (fun F => F ≫ Y2.map f) hP2a.symm))
    (hα3 : T3.naturality f =
      eqToIso (congrArg (fun F => Y2.map f ≫ F) hP3b) ≪≫
      Cat.Hom.isoMk α3 ≪≫ eqToIso (congrArg (fun F => F ≫ Z.map f) hP3a.symm))
    (hαD : D.naturality f =
      eqToIso (congrArg (fun F => ((l ⋙ k).toPseudofunctor.comp P).map f ≫ F) hQb) ≪≫
      Cat.Hom.isoMk αD ≪≫ eqToIso (congrArg (fun F => F ≫ Z.map f) hQa.symm))
    (θa : P1a ⋙ P2a ⋙ P3a ≅ Qa) (θb : P1b ⋙ P2b ⋙ P3b ≅ Qb)
    (hsq : ∀ x : ((l ⋙ k).toPseudofunctor.comp P).obj a,
      (P1b ⋙ P2b ⋙ P3b).map
          ((Functor.rightUnitor (((l ⋙ k).toPseudofunctor.comp P).map f).toFunctor ≪≫
            (Functor.leftUnitor ((l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).map f).toFunctor).symm).hom.app x) ≫
      (P2b ⋙ P3b).map (α1.hom.app x) ≫
      P3b.map (α2.hom.app (P1a.obj x)) ≫
      α3.hom.app ((P1a ⋙ P2a).obj x) ≫
      (Z.map f).toFunctor.map (θa.hom.app x) =
      θb.hom.app ((((l ⋙ k).toPseudofunctor.comp P).map f).toFunctor.obj x) ≫ αD.hom.app x) :
    Bicategory.whiskerLeft (((l ⋙ k).toPseudofunctor.comp P).map f)
        (eqToHom hFb ≫ (Cat.Hom.isoMk θb).hom ≫ eqToHom hQb.symm) ≫
      (D.naturality f).hom =
    ((((T0 ≫ T1) ≫ T2) ≫ T3).naturality f).hom ≫ Bicategory.whiskerRight
      (eqToHom hFa ≫ (Cat.Hom.isoMk θa).hom ≫ eqToHom hQa.symm) (Z.map f) :=
  pasted_modification_square_four_one T0 T1 T2 T3 D f
    hP0a hP0b hP1a hP1b hP2a hP2b hP3a hP3b hQa hQb
    (Functor.rightUnitor (((l ⋙ k).toPseudofunctor.comp P).map f).toFunctor ≪≫
      (Functor.leftUnitor ((l.toPseudofunctor.comp (k.toPseudofunctor.comp P)).map f).toFunctor).symm)
    α1 α2 α3 αD
    (hα0.trans (congrArg₂ Iso.trans rfl
      (congrArg₂ Iso.trans (cat_unitor_iso_eq (((l ⋙ k).toPseudofunctor.comp P).map f)) rfl)))
    hα1 hα2 hα3 hαD θa θb hsq

/-- Naturality of the fibre comparison modification for successive versus direct restriction,
parameterized over the four diagram morphisms so no choice terms are unfolded. -/
public theorem quotientPicard_overmapComposite_modificationNaturality
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {qU : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) (compPullU J U d))}
    (hqU : qU.toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    {qM : ((PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).reindex (Over.map f).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d))
      (PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) (compPullU J U d)))
      (quotientPicardRestriction (J.over V) (compPullVU J f d))}
    (hqM : qM.toStrongTrans = abelianQuotientStackOverMapRestriction J f
      (compPullU J U d).left (compPullU J U d).right (compPullU J U d).hom)
    {pC : (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).Hom
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d))
      (quotientPicardRestriction (J.over V) (compPullVU J f d))
      (quotientPicardRestriction (J.over V) (compPullV J V d))}
    (Fc : QuotientObject.MonoidalStackMorphism (J.over V)
      (compPullVU J f d).left (compPullVU J f d).right
      (compPullV J V d).left (compPullV J V d).right
      (compPullVU J f d).hom (compPullV J V d).hom
      (fun X => quotientPicardMonoidal (J.over V) (compPullVU J f d) ⟨op X⟩)
      (fun X => quotientPicardMonoidal (J.over V) (compPullV J V d) ⟨op X⟩)
      (fun X => quotientPicardSymmetric (J.over V) (compPullVU J f d) ⟨op X⟩)
      (fun X => quotientPicardSymmetric (J.over V) (compPullV J V d) ⟨op X⟩))
    (hFc : pC.toStrongTrans =
      Fc.trans (compCanonIso J f d).left (compCanonIso J f d).right (compCanonIso J f d).w.symm)
    {qV : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget V).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over V) (compPullV J V d))}
    (hqV : qV.toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom V)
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
    (hF : ∀ T : Over V,
      ((((PicardStackDiagram.reindexCompComparison (Over.forget U).op (Over.map f).op
        (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)).comp
        (qU.reindex (Over.map f).op)).comp qM).comp pC).toStrongTrans.app ⟨op T⟩ =
      (compSuccThree J f d T).toCatHom)
    (hG : ∀ T : Over V, qV.toStrongTrans.app ⟨op T⟩ = (compFwdV J d T).toCatHom)
    {T W₀ : Over V} (g : W₀ ⟶ T) :
    Bicategory.whiskerLeft
        (((PicardStackDiagram.ofArrow J d).reindex ((Over.map f).op ⋙ (Over.forget U).op)).diagram.map g.op.toLoc)
        (eqToHom (hF W₀) ≫ (Cat.Hom.isoMk (θ W₀)).hom ≫ eqToHom (hG W₀).symm) ≫
      (qV.toStrongTrans.naturality g.op.toLoc).hom =
    (((((PicardStackDiagram.reindexCompComparison (Over.forget U).op (Over.map f).op
      (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)).comp
      (qU.reindex (Over.map f).op)).comp qM).comp pC).toStrongTrans.naturality g.op.toLoc).hom ≫
      Bicategory.whiskerRight
        (eqToHom (hF T) ≫ (Cat.Hom.isoMk (θ T)).hom ≫ eqToHom (hG T).symm)
        ((PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).diagram.map g.op.toLoc) := by
  have hS1 : ∀ V' : Over U, qU.toStrongTrans.app ⟨op V'⟩ =
      (fwdFunctor J d.left d.right d.hom U V').toCatHom := fun V' =>
    (congrArg (fun τ => τ.app ⟨op V'⟩) hqU).trans
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V'))
  have hS2 : ∀ V' : Over V, qM.toStrongTrans.app ⟨op V'⟩ =
      (compOvermap J f d V').toCatHom := fun V' =>
    (congrArg (fun τ => τ.app ⟨op V'⟩) hqM).trans
      (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f _ _ _ V'))
  have hTUc : ∀ V' : Over V, pC.toStrongTrans.app ⟨op V'⟩ = (compPushC J f d V').toCatHom :=
    fun V' => (congrArg (fun τ => τ.app ⟨op V'⟩) hFc).trans
      (Fc.trans_app (compCanonIso J f d).left (compCanonIso J f d).right
        (compCanonIso J f d).w.symm V')
  have hα1 := sliceRestriction_naturality_spec J U d hqU hS1 ((Over.map f).map g)
  have hα2 := overmapRestriction_naturality_spec J f hqM hS2 g
  have hα3 := trans_naturality_conj (J.over V) (compCanonIso J f d) Fc hFc hTUc g
  have hαD := sliceRestriction_naturality_spec J V d hqV hG g
  exact pasted_modification_square_reindex_three_one (Over.forget U).op (Over.map f).op
    (PicardStackDiagram.reindexCompComparison (Over.forget U).op (Over.map f).op
      (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)).toStrongTrans
    (qU.reindex (Over.map f).op).toStrongTrans qM.toStrongTrans pC.toStrongTrans qV.toStrongTrans
    g.op.toLoc
    (PicardStackDiagram.reindexCompComparison_app (Over.forget U).op (Over.map f).op ⟨op T⟩)
    (PicardStackDiagram.reindexCompComparison_app (Over.forget U).op (Over.map f).op ⟨op W₀⟩)
    (hS1 (Over.mk (T.hom ≫ f))) (hS1 (Over.mk (W₀.hom ≫ f)))
    (hS2 T) (hS2 W₀) (hTUc T) (hTUc W₀) (hG T) (hG W₀) (hF T) (hF W₀)
    (sliceNatOver J U d.left d.right d.hom ((Over.map f).map g))
    (overmapNat J f _ _ _ g)
    (QuotientObject.restrictionPullbackComparison (compCanonIso J f d).left
      (compCanonIso J f d).right (compCanonIso J f d).w.symm g)
    (sliceNatOver J V d.left d.right d.hom g)
    (PicardStackDiagram.reindexCompComparison_naturality (Over.forget U).op (Over.map f).op g.op.toLoc)
    hα1 hα2 hα3 hαD (θ T) (θ W₀)
    (fun x => quotientPicard_overmapComposite_generator_square J f d θ hθ g x)

end HodgeAtoms.Stack
