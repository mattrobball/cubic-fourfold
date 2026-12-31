module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushBaseSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushGeometricIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushNatural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushSectionSquare

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel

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

theorem exists_kappa {Base U V : Scheme.{0}}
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
    (τiso : Nonempty (τ ≫ abelianQuotientStackOverMapRestriction J j ad.left ad.right ad.hom ≅
      selectedPushforwardStackCoherence J q' ad'.hom
        ((J.overMapPullback AddCommGrpCat.{1} j).map ad.hom) l r w))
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
    ∃ κ : map g ⋙ G ≅ G' ⋙ map τ ⋙ coGrothendieckPrecomp (Over.map j)
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom),
      ∀ x, (AsSmall.down.map (κ.hom.app x).base.left).base.left ≫
          (m'.base.inv.app x).left ≫ eqToHom x.fiber.2 =
        (m.base.inv.app ((map g).obj x)).left ≫ eqToHom ((map g).obj x).fiber.2 := by
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationAction d'
  obtain ⟨τi⟩ := τiso
  have he_all := exists_e F site j hq hq' h hj hH hH' d d' f k comm G G' m m' l r w
    hlcompat hrcompat testsχ testsχnat g hg β hβ
  choose e he using fun x' => he_all x'
  obtain ⟨hbase, hb⟩ := transposedChartBaseSquare F site j hq hq' h d d' f k G G' m m'
    testsχ g hg β hβ
  obtain ⟨s, hs⟩ := transposedGeneratorNaturality J j l r w τ τi
  choose t ht using fun x => overmapGeneratorExtension J j (G'.obj x).base
    ((map τ).obj (G'.obj x)).fiber
    (((abelianQuotientStack (J.over q) ad.left ad.right ad.hom).map
      (β x).inv.op.toLoc).toFunctor.obj ((map g ⋙ G).obj x).fiber)
    (s (G'.obj x)) (e x)
  let gen := fun x (W : Over (G'.obj x).base) (p : (G'.obj x).fiber.torsor.sheaf.obj.obj (op W)) =>
    overmapSection J j ad.left ad.right ad.hom (G'.obj x).base ((map τ).obj (G'.obj x)).fiber W
      ((s (G'.obj x)).inv.toIso.hom.hom.hom.app (op W)
        (((G'.obj x).fiber.torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over q').over (G'.obj x).base)).map
            (((J.over q').overPullback AddCommGrpCat.{1} (G'.obj x).base).map l))).hom.app (op W) p))
  suffices hn : ∃ κ : map g ⋙ G ≅ G' ⋙ map τ ⋙ coGrothendieckPrecomp (Over.map j)
        (abelianQuotientStack (J.over q) ad.left ad.right ad.hom),
      ∀ x, (κ.hom.app x).base = (β x).hom by
    obtain ⟨κ, hk⟩ := hn
    refine ⟨κ, ?_⟩
    intro x
    rw [hk]
    exact hbase x
  refine transposedLiftIso J j G' (map g ⋙ G) τ β hb t gen
    (fun a => hs (G'.map a)) ?_
  refine transposedSectionSquare F j hq hq' h d d' f k G G' m m' testsχ g hg β hb
    (fun x W p => (t x).hom.toIso.hom.hom.hom.app
      (op ((overMapSliceForward j (G'.obj x).base).obj W)) (gen x W p)) ?_
  intro x W p
  obtain ⟨z, hz, hsec⟩ := he x W p
  refine ⟨z, hz, ?_⟩
  exact (ht x W _).trans ((congrArg
    (overmapSection J j ad.left ad.right ad.hom (G'.obj x).base
      (((abelianQuotientStack (J.over q) ad.left ad.right ad.hom).map
        (β x).inv.op.toLoc).toFunctor.obj ((map g ⋙ G).obj x).fiber) W) hsec).trans
      (overmapSection_overmapOfSection J j ad.left ad.right ad.hom (G'.obj x).base _ W _))

end HodgeAtoms.Stack.CotangentLocal
