module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushBase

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

set_option backward.isDefEq.respectTransparency false in
theorem transposedSectionSquare {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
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
    (hb : ∀ {x y} (a : x ⟶ y), (Over.map j).map (G'.map a).base ≫ (β y).inv =
      (β x).inv ≫ (G.map ((map g).map a)).base)
    (b : ∀ x (W : Over (G'.obj x).base), (G'.obj x).fiber.torsor.sheaf.obj.obj (op W) →
      (G.obj ((map g).obj x)).fiber.torsor.sheaf.obj.obj
        (op (Over.mk ((Over.map j).map W.hom ≫ (β x).inv))))
    (h :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationAction d'
    ∀ x' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck,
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
        b x' W ((m'.sections x').hom.app (op W) (ULift.up e')) =
            ((m.sections ((map g).obj x')).hom.app
              (op (Over.mk ((Over.map j).map W.hom ≫ (β x').inv))) (ULift.up e₀))) :
    ∀ {x y} (a : x ⟶ y) (W : Over (G'.obj x).base)
      (p : (G'.obj x).fiber.torsor.sheaf.obj.obj (op W)),
      HEq (b y ((Over.map (G'.map a).base).obj W)
        ((G'.map a).fiber.toIso.hom.hom.hom.app (op W) p))
        ((G.map ((map g).map a)).fiber.toIso.hom.hom.hom.app
          (op (Over.mk ((Over.map j).map W.hom ≫ (β x).inv))) (b x W p)) := by
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  letI := conormalTranslationGrpObjAdapter H'
  letI := conormalTranslationAction d'
  intro x y a W p
  let e := ((m'.sections x).inv.app (op W) p).down
  have hp : p = (m'.sections x).hom.app (op W) (ULift.up e) :=
    (((m'.sections x).app (op W)).inv_hom_id_apply p).symm
  obtain ⟨e', he', hp'⟩ := m'.naturality a W e
  obtain ⟨u, hu, hu'⟩ := h x W e
  obtain ⟨v, hv, hv'⟩ := h y ((Over.map (G'.map a).base).obj W) e'
  obtain ⟨w, hw, hw'⟩ := m.naturality ((map g).map a)
    (Over.mk ((Over.map j).map W.hom ≫ (β x).inv)) u
  rw [hp, ← hp', hv', hu', ← hw']
  have heq : (Over.map j).map (W.hom ≫ (G'.map a).base) ≫ (β y).inv =
      ((Over.map j).map W.hom ≫ (β x).inv) ≫ (G.map ((map g).map a)).base := by
    rw [Functor.map_comp, Category.assoc, hb, Category.assoc]
  refine transposedSectionHEq m ((map g).obj y) heq v w ?_
  rw [hv, hw, Over.comp_left, hu, he', Over.comp_left]
  simp only [Category.assoc]
  rw [hg.naturality a]
  rfl

end HodgeAtoms.Stack.CotangentLocal
