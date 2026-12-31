module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushBase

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

private theorem chartBaseCancellation {A B C D E : Scheme.{0}} (p : A ⟶ B)
    (h : B = C) (x : C ⟶ D) (y : D ⟶ C) (hxy : x ≫ y = 𝟙 _) (h' : D = D)
    (l : C = E) (r : B = E) :
    (p ≫ eqToHom h ≫ x ≫ eqToHom h') ≫ y ≫ eqToHom l = p ≫ eqToHom r := by
  rw [eqToHom_refl, Category.comp_id, Category.assoc, Category.assoc,
    ← Category.assoc x, hxy, Category.id_comp, eqToHom_trans]

private theorem chartBaseSquareCancel {X Y X' Y' Z T Z' T' A B : Scheme.{0}}
    (i : X ⟶ X') (j : Y ⟶ Y') (u : X ⟶ Y) (v : X' ⟶ Y')
    (x : X ⟶ Z) (y : Y ⟶ T) (x' : X' ⟶ Z') (y' : Y' ⟶ T')
    (a : Z = A) (b : T = B) (a' : Z' = A) (b' : T' = B)
    (f : A ⟶ B) (hi : i ≫ x' ≫ eqToHom a' = x ≫ eqToHom a)
    (hj : j ≫ y' ≫ eqToHom b' = y ≫ eqToHom b)
    (hu : u ≫ y ≫ eqToHom b = (x ≫ eqToHom a) ≫ f)
    (hv : v ≫ y' ≫ eqToHom b' = (x' ≫ eqToHom a') ≫ f)
    (hy : IsIso y') : i ≫ v = u ≫ j := by
  apply (cancel_mono y').mp
  apply (cancel_mono (eqToHom b')).mp
  rw [Category.assoc, Category.assoc, Category.assoc, hv, ← Category.assoc, hi,
    Category.assoc u j, hj, hu]

theorem transposedChartBaseSquare {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    {q q' : AsSmall.{1} F.CoGrothendieck} (j : q' ⟶ q)
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = V)
    (h : V ⟶ U)
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H')
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    {ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1})}
    (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
    (G' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck)
    (m : conormalQuotientPointModel d ad (normalSheafChartTests F q hq) G)
    (m' : conormalQuotientPointModel d' ad' (normalSheafChartTests F q' hq') G')
    (testsχ : ∀ T : Over q', (normalSheafChartTests F q hq).obj ((Over.map j).obj T) =
      (Over.map h).obj ((normalSheafChartTests F q' hq').obj T))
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
    (∀ x, ((normalSheafChartTests F q hq).map (β x).hom).left ≫
          (m'.base.inv.app x).left ≫ eqToHom x.fiber.2 =
        (m.base.inv.app ((map g).obj x)).left ≫ eqToHom ((map g).obj x).fiber.2) ∧
    ∀ {x y} (a : x ⟶ y), (Over.map j).map (G'.map a).base ≫ (β y).inv =
      (β x).inv ≫ (G.map ((map g).map a)).base := by
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationAction d'
  have hc (z) : ((normalSheafChartTests F q hq).map (β z).hom).left ≫
          (m'.base.inv.app z).left ≫ eqToHom z.fiber.2 =
        (m.base.inv.app ((map g).obj z)).left ≫ eqToHom ((map g).obj z).fiber.2 := by
      rw [hβ]
      exact chartBaseCancellation _ _ _ _ (congrArg Over.Hom.left (m'.base.hom_inv_id_app z))
        (congrArg Over.left (testsχ (G'.obj z).base)).symm z.fiber.2 ((map g).obj z).fiber.2
  refine ⟨hc, ?_⟩
  intro x y a
  apply (cancel_epi (β x).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply (cancel_mono (β y).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  haveI := (normalSheafChartTests_site F site q hq).1
  apply (normalSheafChartTests F q hq).map_injective
  apply Over.OverMorphism.ext
  rw [Functor.map_comp, Functor.map_comp, Over.comp_left, Over.comp_left]
  have ht : ((normalSheafChartTests F q hq).map ((Over.map j).map (G'.map a).base)).left =
      ((normalSheafChartTests F q' hq').map (G'.map a).base).left := rfl
  rw [ht]
  haveI : IsIso (m'.base.inv.app y).left := by
    exact ⟨(m'.base.hom.app y).left, congrArg Over.Hom.left (m'.base.inv_hom_id_app y),
      congrArg Over.Hom.left (m'.base.hom_inv_id_app y)⟩
  exact chartBaseSquareCancel _ _ _ _ _ _ _ _ _ _ _ _ a.base
    (hc x) (hc y) (conormalPointBaseNaturality m ((map g).map a))
      (conormalPointBaseNaturality m' a) ‹IsIso _›

end HodgeAtoms.Stack.CotangentLocal
