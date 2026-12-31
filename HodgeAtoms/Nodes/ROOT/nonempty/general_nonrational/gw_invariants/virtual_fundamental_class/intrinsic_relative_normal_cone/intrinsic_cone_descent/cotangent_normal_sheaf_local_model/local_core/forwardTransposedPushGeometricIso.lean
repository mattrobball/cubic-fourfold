module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushSections
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api

import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option backward.isDefEq.respectTransparency false in
theorem exists_e {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    {q q' : AsSmall.{1} F.CoGrothendieck} (j : q' ⟶ q)
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = V)
    (h : V ⟶ U)
    (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h)
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (d : E ⟶ H) (d' : E' ⟶ H')
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (comm : (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom)
    {ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1})}
    (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
    (G' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck)
    (m : conormalQuotientPointModel d ad (normalSheafChartTests F q hq) G)
    (m' : conormalQuotientPointModel d' ad' (normalSheafChartTests F q' hq') G')
    (l : ad'.left ⟶ (J.overMapPullback AddCommGrpCat.{1} j).obj ad.left)
    (r : ad'.right ⟶ (J.overMapPullback AddCommGrpCat.{1} j).obj ad.right)
    (w : ad'.hom ≫ r = l ≫ (J.overMapPullback AddCommGrpCat.{1} j).map ad.hom)
    (hlcompat : letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI := conormalTranslationGrpObjAdapter H'
      letI := conormalTranslationAction d'
      ∀ (T : Over q')
        (x : (normalSheafChartTests F q' hq').obj T ⟶
          ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X)
        (y : (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
          ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X),
        y.left = x.left ≫ specMap h H H' k →
        l.hom.app (op T) (m'.groupPoints.hom.app (op T) (ULift.up x)) =
          m.groupPoints.hom.app (op ((Over.map j).obj T)) (ULift.up y))
    (hrcompat : letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI := conormalTranslationGrpObjAdapter H'
      letI := conormalTranslationAction d'
      ∀ (T : Over q')
        (x : (normalSheafChartTests F q' hq').obj T ⟶
          ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)
        (y : (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
          ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X),
        y.left = x.left ≫ specMap h E E' f →
        r.hom.app (op T) (m'.conePoints.hom.app (op T) (ULift.up x)) =
          m.conePoints.hom.app (op ((Over.map j).obj T)) (ULift.up y))
    (testsχ : ∀ T : Over q', (normalSheafChartTests F q hq).obj ((Over.map j).obj T) =
      (Over.map h).obj ((normalSheafChartTests F q' hq').obj T))
    (testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      ((normalSheafChartTests F q hq).map ((Over.map j).map φ)).left ≫
          (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ ((normalSheafChartTests F q' hq').map φ).left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (hg : conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g)
    (β : ∀ x' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck,
      (G.obj ((map g).obj x')).base ≅ (Over.map j).obj (G'.obj x').base)
    (hβ : letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI := conormalTranslationGrpObjAdapter H'
      letI := conormalTranslationAction d'
      ∀ x' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck,
      ((normalSheafChartTests F q hq).map (β x').hom).left =
      (m.base.inv.app ((map g).obj x')).left ≫ eqToHom (hg.overTest x') ≫
        (m'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (G'.obj x').base)).symm) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationAction d'
    ∀ x' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck,
    ∃ e : QuotientObject.pushforwardObj
        (((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map l)
        (((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map r)
        (by rw [← Functor.map_comp, ← Functor.map_comp, w]) (G'.obj x').fiber ≅
      (overmapFunctor J j ad.left ad.right ad.hom (G'.obj x').base).obj
        (((abelianQuotientStack (J.over q) ad.left ad.right ad.hom).map
          (β x').inv.op.toLoc).toFunctor.obj ((map g ⋙ G).obj x').fiber),
    ∀ (W : Over (G'.obj x').base)
      (e' : (Over.post (normalSheafChartTests F q' hq') ⋙
          Over.map (m'.base.inv.app x')).obj W ⟶
        Over.mk ((conormalQuotientTotal d').obj x').fiber.π),
      ∃ e₀ : (Over.post (normalSheafChartTests F q hq) ⋙
            Over.map (m.base.inv.app ((map g).obj x'))).obj
            (Over.mk ((Over.map j).map W.hom ≫ (β x').inv)) ⟶
          Over.mk ((conormalQuotientTotal d).obj ((map g).obj x')).fiber.π,
        e₀.left.left = eqToHom (congrArg Over.left (testsχ W.left)) ≫ e'.left.left ≫
            hg.unit x' ∧
        e.hom.toIso.hom.hom.hom.app (op W)
            (((G'.obj x').fiber.torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over q').over (G'.obj x').base)).map
                (((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map l))).hom.app
              (op W) ((m'.sections x').hom.app (op W) (ULift.up e'))) =
          overmapOfSection J j ad.left ad.right ad.hom (G'.obj x').base
            (((abelianQuotientStack (J.over q) ad.left ad.right ad.hom).map
              (β x').inv.op.toLoc).toFunctor.obj ((map g ⋙ G).obj x').fiber) W
            ((m.sections ((map g).obj x')).hom.app
              (op (Over.mk ((Over.map j).map W.hom ≫ (β x').inv))) (ULift.up e₀)) := by
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationAction d'
  let mW' : NormalQuotientPointModel ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom
      ad'.hom (normalSheafChartTests F q' hq') (conormalQuotientTotal d') G' := m'
  let p : @NormalQuotientPushforward V U _ _ _ _ (conormalTranslationGrpObjAdapter H')
      (conormalTranslationAction d') (conormalTranslationGrpObjAdapter H)
      (conormalTranslationAction d) _ _ h (specMap h H H' k) (specMap h E E' f)
      (conormalQuotientTotal d') (map g ⋙ conormalQuotientTotal d) := hg
  let mW : NormalQuotientPointModel ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom
      ad.hom (normalSheafChartTests F q hq) (map g ⋙ conormalQuotientTotal d)
      (map g ⋙ G) :=
    { base := Functor.isoWhiskerLeft (map g) m.base
      groupPoints := m.groupPoints
      conePoints := m.conePoints
      differential := m.differential
      sections := fun z => m.sections ((map g).obj z)
      overCone := fun z => m.overCone ((map g).obj z)
      equivariant := fun z => m.equivariant ((map g).obj z)
      naturality := fun f => m.naturality ((map g).map f) }
  have hβW : ∀ x' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck,
      ((normalSheafChartTests F q hq).map (β x').hom).left =
      (mW.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫
        (mW'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (G'.obj x').base)).symm := hβ
  have comm' : ∀ x' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck,
      ((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map ad'.hom ≫
          ((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map r =
        ((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map l ≫
          ((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x').base).map
            ((J.overMapPullback AddCommGrpCat.{1} j).map ad.hom) := by
    intro x'
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  have hl' : ∀ (T : Over q') (x : (normalSheafChartTests F q' hq').obj T ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X)
      (y : (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X),
      y.left = (eqToHom (testsχ T)).left ≫ x.left ≫ specMap h H H' k →
      l.hom.app (op T) (mW'.groupPoints.hom.app (op T) (ULift.up x)) =
        mW.groupPoints.hom.app (op ((Over.map j).obj T)) (ULift.up y) := by
    intro T x y hy
    have e1 : (eqToHom (testsχ T)).left = 𝟙 _ := by
      rw [Over.eqToHom_left]; exact eqToHom_refl _ _
    exact hlcompat T x y (by rw [hy, e1, Category.id_comp])
  have hr' : ∀ (T : Over q') (x : (normalSheafChartTests F q' hq').obj T ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)
      (y : (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X),
      y.left = (eqToHom (testsχ T)).left ≫ x.left ≫ specMap h E E' f →
      r.hom.app (op T) (mW'.conePoints.hom.app (op T) (ULift.up x)) =
        mW.conePoints.hom.app (op ((Over.map j).obj T)) (ULift.up y) := by
    intro T x y hy
    have e1 : (eqToHom (testsχ T)).left = 𝟙 _ := by
      rw [Over.eqToHom_left]; exact eqToHom_refl _ _
    exact hrcompat T x y (by rw [hy, e1, Category.id_comp])
  choose e he using fun x' => NormalQuotientPushforward.exists_pushforwardIso
    (x' := x') (C₀ := AsSmall.{1} F.CoGrothendieck) (J₀ := J) (q' := q') (q := q)
    (U' := V) (U := U)
    (A' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X)
    (C' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)
    (A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X)
    (C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X)
    (δ' := ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom)
    (δ := ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom)
    (B₀' := ad'.left) (B₁' := ad'.right) (d' := ad'.hom)
    (B₀ := ad.left) (B₁ := ad.right) (d := ad.hom)
    (tests' := normalSheafChartTests F q' hq') (tests := normalSheafChartTests F q hq)
    (geom' := conormalQuotientTotal d') (geom := map g ⋙ conormalQuotientTotal d)
    (picard' := G') (picard := map g ⋙ G)
    (h := h) (a := specMap h H H' k) (c := specMap h E E' f)
    (j := j) (m' := mW') (m := mW) (p := p) (testsχ := testsχ)
    (testsχnat := testsχnat) (β := β) (hβ := hβW) (l := l) (r := r)
    (comm := comm' x') (hl := hl') (hr := hr')
  intro x'
  refine ⟨e x', fun W e' => ?_⟩
  obtain ⟨e₀, he₀left, he₀app⟩ := NormalQuotientPushforward.sectionMap_apply
    (x' := x') (j := j)
    (A' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X)
    (C' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)
    (A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X)
    (C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X)
    (δ' := ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom)
    (δ := ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom)
    (B₀' := ad'.left) (B₁' := ad'.right) (d' := ad'.hom)
    (B₀ := ad.left) (B₁ := ad.right) (d := ad.hom)
    (tests' := normalSheafChartTests F q' hq') (tests := normalSheafChartTests F q hq)
    (geom' := conormalQuotientTotal d') (geom := map g ⋙ conormalQuotientTotal d)
    (picard' := G') (picard := map g ⋙ G)
    (h := h) (a := specMap h H H' k) (c := specMap h E E' f)
    (m' := mW') (m := mW) (p := p) (testsχ := testsχ) (testsχnat := testsχnat)
    (β := β) (hβ := hβW) W e'
  exact ⟨e₀, he₀left, (he x' W ((mW'.sections x').hom.app (op W) (ULift.up e'))).trans
    he₀app⟩

end HodgeAtoms.Stack.CotangentLocal
