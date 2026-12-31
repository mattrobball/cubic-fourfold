module
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.test_iso.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedInverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushKappa
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests.api
import StacksFrontier.CategoryTheory.Comma.SliceRebase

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

/- Points of a relative symmetric spectrum, read as the sections of a sheaf on a slice. -/
set_option quotPrecheck false in
local notation "Points(" F ", " W ", " q ", " hq ", " E ", " B ")" =>
  ((normalSheafChartTests (U := W) F q hq).op ⋙
      yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
    (B).obj ⋙ forget AddCommGrpCat.{1})

/- The identification of points with sections is additive. -/
set_option quotPrecheck false in
local notation "PointsAdd(" F ", " W ", " q ", " hq ", " E ", " p ")" =>
  (∀ V (x y : (normalSheafChartTests (U := W) F q hq).obj V ⟶
      ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X),
    letI := conormalTranslationGrpObjAdapter E
    (p).hom.app (op V) (ULift.up (x * y)) =
      (p).hom.app (op V) (ULift.up x) + (p).hom.app (op V) (ULift.up y))

/- The identifications of points with sections carry a map of quasi-coherent sheaves to
the given map of sheaves. -/
set_option quotPrecheck false in
local notation "PointsMap(" F ", " W ", " q ", " hq ", " d ", " ad ", " pH ", " pE ")" =>
  (∀ V (v : (normalSheafChartTests (U := W) F q hq).obj V ⟶
      ((relativeSpecSymmetricAlgebraAddGrp W).obj (op _)).X),
    (ad).hom.hom.app (op V) ((pH).hom.app (op V) (ULift.up v)) =
      (pE).hom.app (op V)
        (ULift.up (v ≫ ((relativeSpecSymmetricAlgebraAddGrp W).map (Quiver.Hom.op d)).hom.hom)))

set_option backward.isDefEq.respectTransparency false in
/-- A map of abelian quotient stacks over a change of slices is the pushforward along
a map of arrows of sheaves which, read on points of the four relative spectra, is
composition with the two given maps of schemes. -/
structure IsTransposedChartPush {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    {q q' : AsSmall.{1} F.CoGrothendieck} (j : q' ⟶ q)
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = V)
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (b : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    {ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1})}
    (pH : Points(F, U, q, hq, H, ad.left)) (pE : Points(F, U, q, hq, E, ad.right))
    (pH' : Points(F, V, q', hq', H', ad'.left)) (pE' : Points(F, V, q', hq', E', ad'.right))
    (τ : abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom ⟶
      (Over.map j).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom)) : Prop where
  exists_transpose :
    let pull := J.overMapPullback AddCommGrpCat.{1} j
    ∃ (l : ad'.left ⟶ pull.obj ad.left) (r : ad'.right ⟶ pull.obj ad.right)
      (w : ad'.hom ≫ r = l ≫ pull.map ad.hom),
      (∀ (T : Over q')
          (x : (normalSheafChartTests F q' hq').obj T ⟶
            ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X)
          (y : (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
            ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X),
          y.left = x.left ≫ a →
          l.hom.app (op T) (pH'.hom.app (op T) (ULift.up x)) =
            pH.hom.app (op ((Over.map j).obj T)) (ULift.up y)) ∧
      (∀ (T : Over q')
          (x : (normalSheafChartTests F q' hq').obj T ⟶
            ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)
          (y : (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
            ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X),
          y.left = x.left ≫ b →
          r.hom.app (op T) (pE'.hom.app (op T) (ULift.up x)) =
            pE.hom.app (op ((Over.map j).obj T)) (ULift.up y)) ∧
      Nonempty (τ ≫ abelianQuotientStackOverMapRestriction J j ad.left ad.right ad.hom ≅
        selectedPushforwardStackCoherence J q' ad'.hom (pull.map ad.hom) l r w)

set_option backward.isDefEq.respectTransparency false in
/-- A commuting square of maps of quasi-coherent sheaves over a map of charts has a
transposed map of the abelian quotient stacks which model its two sides. -/
theorem exists_transposedChartPush {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    {q q' : AsSmall.{1} F.CoGrothendieck} (j : q' ⟶ q)
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = V)
    (h : V ⟶ U)
    (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h)
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H')
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (comm : (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom)
    {ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1})}
    (pH : Points(F, U, q, hq, H, ad.left)) (pE : Points(F, U, q, hq, E, ad.right))
    (pH' : Points(F, V, q', hq', H', ad'.left)) (pE' : Points(F, V, q', hq', E', ad'.right))
    (addH : PointsAdd(F, U, q, hq, H, pH)) (addE : PointsAdd(F, U, q, hq, E, pE))
    (addH' : PointsAdd(F, V, q', hq', H', pH')) (addE' : PointsAdd(F, V, q', hq', E', pE'))
    (natural : PointsMap(F, U, q, hq, d, ad, pH, pE))
    (natural' : PointsMap(F, V, q', hq', d', ad', pH', pE')) :
    ∃ τ, IsTransposedChartPush F j hq hq' (specMap h H H' k) (specMap h E E' f)
      pH pE pH' pE' τ := by
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationGrpObjAdapter E'
  letI := conormalTranslationGrpObjAdapter E
  let σH : (Over.map j).op ⋙ ad.left.obj ≅
      ((J.overMapPullback AddCommGrpCat.{1} j).obj ad.left).obj :=
    NatIso.ofComponents (fun X => Iso.refl _) (by intro X Y φ; ext s; rfl)
  let σE : (Over.map j).op ⋙ ad.right.obj ≅
      ((J.overMapPullback AddCommGrpCat.{1} j).obj ad.right).obj :=
    NatIso.ofComponents (fun X => Iso.refl _) (by intro X Y φ; ext s; rfl)
  obtain ⟨l, r, w, hl, hr⟩ := exists_sheafMap_square_of_pointIso (Over.map j)
    ad'.hom ad.hom ((J.overMapPullback AddCommGrpCat.{1} j).map ad.hom)
    pH' pE' pH pE
    (fun X ⟨x⟩ ⟨y⟩ => ULift.up ((show (normalSheafChartTests F q' hq').obj X.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X from x) *
      (show (normalSheafChartTests F q' hq').obj X.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X from y)))
    (fun X ⟨x⟩ ⟨y⟩ => ULift.up ((show (normalSheafChartTests F q' hq').obj X.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X from x) *
      (show (normalSheafChartTests F q' hq').obj X.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X from y)))
    (fun Y ⟨x⟩ ⟨y⟩ => ULift.up ((show (normalSheafChartTests F q hq).obj Y.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X from x) *
      (show (normalSheafChartTests F q hq).obj Y.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X from y)))
    (fun Y ⟨x⟩ ⟨y⟩ => ULift.up ((show (normalSheafChartTests F q hq).obj Y.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X from x) *
      (show (normalSheafChartTests F q hq).obj Y.unop ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X from y)))
    (fun X ⟨x⟩ ⟨y⟩ => addH' X.unop x y)
    (fun X ⟨x⟩ ⟨y⟩ => addE' X.unop x y)
    (fun Y ⟨x⟩ ⟨y⟩ => addH Y.unop x y)
    (fun Y ⟨x⟩ ⟨y⟩ => addE Y.unop x y)
    (fun X a => ULift.up (chartChangePoint F j hq hq' h hj k X.unop a.down))
    (fun X a => ULift.up (chartChangePoint F j hq hq' h hj f X.unop a.down))
    (fun φ ⟨x⟩ => congrArg ULift.up (chartChangePoint_nat F j hq hq' h hj k φ.unop x))
    (fun φ ⟨x⟩ => congrArg ULift.up (chartChangePoint_nat F j hq hq' h hj f φ.unop x))
    (fun X ⟨x⟩ ⟨y⟩ => congrArg ULift.up (chartChangePoint_mul F j hq hq' h hj k X.unop x y))
    (fun X ⟨x⟩ ⟨y⟩ => congrArg ULift.up (chartChangePoint_mul F j hq hq' h hj f X.unop x y))
    (fun X a => ULift.up (a.down ≫ ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom))
    (fun Y a => ULift.up (a.down ≫ ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom))
    (fun X ⟨v⟩ => natural' X.unop v)
    (fun Y ⟨v⟩ => natural Y.unop v)
    (fun X ⟨x⟩ => congrArg ULift.up
      (chartChangePoint_δ (F := F) (j := j) (hq := hq) (hq' := hq') (h := h)
        (d := d) (d' := d') (f := f) (k := k) (hj := hj) (comm := comm) X.unop x))
    σH σE (fun X s => rfl)
  haveI : ∀ a : LocallyDiscrete (Over q')ᵒᵖ,
      ((abelianQuotientStackOverMapRestriction J j ad.left ad.right ad.hom).app a).toFunctor.IsEquivalence :=
    fun a => abelianQuotientStackOverMapRestriction_app_isEquivalence J j ad.left ad.right ad.hom a.as.unop
  obtain ⟨β, ⟨hβ⟩, -⟩ := exists_strongTrans_comp_iso_id_of_app_isEquivalence
    (abelianQuotientStackOverMapRestriction J j ad.left ad.right ad.hom)
  refine ⟨HodgeAtoms.Stack.selectedPushforwardStackCoherence J q' ad'.hom
      ((J.overMapPullback AddCommGrpCat.{1} j).map ad.hom) l r w ≫ β,
    ⟨⟨l, r, w, ?_, ?_, ?_⟩⟩⟩
  · intro T x y hy
    have hxy : chartChangePoint F j hq hq' h hj k T x = y :=
      Over.OverMorphism.ext (by rw [chartChangePoint_left]; exact hy.symm)
    rw [hl (op T) (ULift.up x)]
    show σH.hom.app (op T) (pH.hom.app (op ((Over.map j).obj T))
      (ULift.up (chartChangePoint F j hq hq' h hj k T x))) = _
    rw [hxy]
    rfl
  · intro T x y hy
    have hxy : chartChangePoint F j hq hq' h hj f T x = y :=
      Over.OverMorphism.ext (by rw [chartChangePoint_left]; exact hy.symm)
    rw [hr (op T) (ULift.up x)]
    show σE.hom.app (op T) (pE.hom.app (op ((Over.map j).obj T))
      (ULift.up (chartChangePoint F j hq hq' h hj f T x))) = _
    rw [hxy]
    rfl
  · exact ⟨Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ hβ ≪≫
      Bicategory.rightUnitor _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The geometric extension of torsors and the transposed map of abelian quotient
stacks agree under the point models of the two geometric quotients. -/
theorem transposedChartPush_geometric {Base U V : Scheme.{0}}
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
    (τ : abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom ⟶
      (Over.map j).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom))
    (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
    (G' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck)
    (m : conormalQuotientPointModel d ad (normalSheafChartTests F q hq) G)
    (m' : conormalQuotientPointModel d' ad' (normalSheafChartTests F q' hq') G')
    (hτ : letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI := conormalTranslationGrpObjAdapter H'
      letI := conormalTranslationAction d'
      IsTransposedChartPush F j hq hq' (specMap h H H' k) (specMap h E E' f)
        m.groupPoints m.conePoints m'.groupPoints m'.conePoints τ)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (hg : conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationAction d'
    ∃ κ : map g ⋙ G ≅ G' ⋙ map τ ⋙ coGrothendieckPrecomp (Over.map j)
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom),
      ∀ x, (AsSmall.down.map (κ.hom.app x).base.left).base.left ≫
          (m'.base.inv.app x).left ≫ eqToHom x.fiber.2 =
        (m.base.inv.app ((map g).obj x)).left ≫ eqToHom ((map g).obj x).fiber.2 := by
  let _ := conormalTranslationGrpObjAdapter H'
  let _ := conormalTranslationAction d'
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d
  obtain ⟨l, r, w, hlcompat, hrcompat, ⟨τiso⟩⟩ := hτ.exists_transpose
  have testsχ : ∀ T : Over q', (normalSheafChartTests F q hq).obj ((Over.map j).obj T) =
      (Over.map h).obj ((normalSheafChartTests F q' hq').obj T) := by
    intro T
    refine Stacks.CategoryTheory.Over.obj_ext (h := rfl) ?_
    simp only [eqToHom_refl, Category.id_comp]
    show (AsSmall.down.map (T.hom ≫ j)).base.left ≫ eqToHom hq =
        ((AsSmall.down.map T.hom).base.left ≫ eqToHom hq') ≫ h
    rw [show (AsSmall.down.map (T.hom ≫ j)).base.left =
        (AsSmall.down.map T.hom).base.left ≫ (AsSmall.down.map j).base.left from rfl]
    simp only [Category.assoc]
    rw [hj]
  have testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      ((normalSheafChartTests F q hq).map ((Over.map j).map φ)).left ≫
          (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ ((normalSheafChartTests F q' hq').map φ).left := by
    intro T₁ T₂ φ
    have e1 : (eqToHom (testsχ T₂)).left = 𝟙 _ := by
      rw [Over.eqToHom_left]; exact eqToHom_refl _ _
    have e2 : (eqToHom (testsχ T₁)).left = 𝟙 _ := by
      rw [Over.eqToHom_left]; exact eqToHom_refl _ _
    rw [e1, e2, Category.comp_id, Category.id_comp]
    rfl
  have hβgen : ∀ x', ∃ βx : (G.obj ((map g).obj x')).base ≅
        (Over.map j).obj (G'.obj x').base,
      ((normalSheafChartTests F q hq).map βx.hom).left =
        (m.base.inv.app ((map g).obj x')).left ≫ eqToHom (hg.overTest x') ≫
          (m'.base.app x').hom.left ≫
          eqToHom (congrArg Over.left (testsχ (G'.obj x').base)).symm := by
    intro x'
    set U'base := (G'.obj x').base with hU_def
    set B := (G.obj ((map g).obj x')).base with hB_def
    let hg2iso : ((conormalQuotientTotal d).obj ((map g).obj x')).base ≅
        Over.mk (eqToHom (rfl :
            (AsSmall.down.obj U'base.left).base.left =
              (AsSmall.down.obj U'base.left).base.left).symm ≫
          (AsSmall.down.map (U'base.hom ≫ j)).base.left ≫ eqToHom hq) := by
      refine Over.isoMk ⟨eqToHom (hg.overTest x') ≫ (m'.base.app x').hom.left,
        (m'.base.inv.app x').left ≫ eqToHom (hg.overTest x').symm, ?_, ?_⟩ ?_
      · have h2 : (m'.base.app x').hom.left ≫ (m'.base.inv.app x').left = 𝟙 _ := by
          simpa using congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.hom_inv_id)
        calc (eqToHom (hg.overTest x') ≫ (m'.base.app x').hom.left) ≫
              ((m'.base.inv.app x').left ≫ eqToHom (hg.overTest x').symm)
            = eqToHom (hg.overTest x') ≫ ((m'.base.app x').hom.left ≫
                (m'.base.inv.app x').left) ≫ eqToHom (hg.overTest x').symm := by
              simp only [Category.assoc]
          _ = eqToHom (hg.overTest x') ≫ eqToHom (hg.overTest x').symm := by
              rw [h2]
              exact congrArg _ (Category.id_comp _)
          _ = 𝟙 _ := by
              rw [eqToHom_trans, eqToHom_refl]
      · have h2 : (m'.base.inv.app x').left ≫ (m'.base.app x').hom.left = 𝟙 _ := by
          simpa using congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.inv_hom_id)
        calc ((m'.base.inv.app x').left ≫ eqToHom (hg.overTest x').symm) ≫
              (eqToHom (hg.overTest x') ≫ (m'.base.app x').hom.left)
            = (m'.base.inv.app x').left ≫
                ((eqToHom (hg.overTest x').symm ≫ eqToHom (hg.overTest x')) ≫
                  (m'.base.app x').hom.left) := by
              simp only [Category.assoc]
          _ = (m'.base.inv.app x').left ≫ (m'.base.app x').hom.left := by
              rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
          _ = 𝟙 _ := h2
      · simp only [eqToHom_refl, Category.id_comp, Category.assoc]
        calc (eqToHom (hg.overTest x') ≫ (m'.base.app x').hom.left) ≫
              ((AsSmall.down.map (U'base.hom ≫ j)).base.left ≫ eqToHom hq)
            = eqToHom (hg.overTest x') ≫ ((m'.base.app x').hom.left ≫
                ((AsSmall.down.map U'base.hom).base.left ≫
                  (AsSmall.down.map j).base.left ≫ eqToHom hq)) := by
              rw [show (AsSmall.down.map (U'base.hom ≫ j)).base.left =
                  (AsSmall.down.map U'base.hom).base.left ≫
                    (AsSmall.down.map j).base.left from rfl]
              simp only [Category.assoc]
          _ = eqToHom (hg.overTest x') ≫ ((m'.base.app x').hom.left ≫
                ((AsSmall.down.map U'base.hom).base.left ≫ eqToHom hq' ≫ h)) := by
              rw [hj]
          _ = eqToHom (hg.overTest x') ≫ (((m'.base.app x').hom.left ≫
                ((normalSheafChartTests F q' hq').obj U'base).hom) ≫ h) := by
              rw [show ((normalSheafChartTests F q' hq').obj U'base).hom =
                  (AsSmall.down.map U'base.hom).base.left ≫ eqToHom hq' from rfl]
              simp only [Category.assoc]
          _ = eqToHom (hg.overTest x') ≫ (((conormalQuotientTotal d').obj x').base.hom ≫ h) := by
              have hw : (m'.base.app x').hom.left ≫
                    ((normalSheafChartTests F q' hq').obj U'base).hom =
                  ((conormalQuotientTotal d').obj x').base.hom :=
                Over.w (m'.base.app x').hom
              rw [hw]
          _ = ((map g ⋙ conormalQuotientTotal d).obj x').base.hom :=
              (hg.overChart x').symm
    obtain ⟨βx, hβx⟩ := normalSheafChartTests_lift_iso F site q hq B
      (U'base.hom ≫ j) rfl
      (eqToHom (rfl :
          (AsSmall.down.obj U'base.left).base.left =
            (AsSmall.down.obj U'base.left).base.left).symm ≫
        (AsSmall.down.map (U'base.hom ≫ j)).base.left ≫ eqToHom hq) rfl
      ((m.base.app ((map g).obj x')).symm ≪≫ hg2iso)
    refine ⟨βx, ?_⟩
    simp only [eqToHom_refl, Category.comp_id] at hβx
    have htest : ((normalSheafChartTests F q hq).map βx.hom).left =
        (AsSmall.down.map βx.hom.left).base.left := by
      simp only [normalSheafChartTests, Functor.comp_map, Over.post_map]
      rfl
    rw [htest, ← hβx]
    have hinvapp : ((m.base.app ((map g).obj x')).inv).left =
        (m.base.inv.app ((map g).obj x')).left := by simp
    simp only [eqToHom_refl, Category.comp_id]
    show ((m.base.app ((map g).obj x')).inv).left ≫
        (eqToHom (hg.overTest x') ≫ (m'.base.app x').hom.left) = _
    rw [hinvapp]
  choose β hβ using hβgen
  exact exists_kappa F site j hq hq' h hj hH hH' d d' f k comm τ G G' m m' l r w hlcompat hrcompat ⟨τiso⟩ testsχ testsχnat g hg β hβ

end HodgeAtoms.Stack.CotangentLocal
