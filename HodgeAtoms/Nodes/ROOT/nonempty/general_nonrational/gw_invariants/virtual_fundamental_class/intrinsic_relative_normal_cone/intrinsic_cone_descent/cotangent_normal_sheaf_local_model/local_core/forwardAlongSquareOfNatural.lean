module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlong
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPush
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlongSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.sliceRestrictionComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChangeArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The object of the big flat site given by a scheme over the stack. -/
set_option quotPrecheck false in
local notation "slicePoint(" F ", " u ", " U ")" =>
  ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck))

set_option quotPrecheck false in
local notation "sliceObject(" F ", " u ", " U ")" =>
  ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj slicePoint(F, u, U))

/- Points of a relative symmetric spectrum, read as the sections of a sheaf on a slice. -/
set_option quotPrecheck false in
local notation "Points(" F ", " W ", " q ", " hq ", " E ", " B ")" =>
  ((normalSheafChartTests (U := W) F q hq).op ⋙
      yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
    (B).obj ⋙ forget AddCommGrpCat.{1})

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Chart maps represented along two slice maps form the square of a change of charts if
the slice maps are comparable through every transposed map of the abelian quotient stacks. -/
theorem chartForwardAlong_square_of_natural {Base U V : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (P : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2})
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    (v : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (h : V ⟶ U)
    (cell : (show (schemeStack V).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor from v) ≅ schemeStackMap h ≫ u)
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H')
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (comm : (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom)
    (c : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (hf : c.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f)
    (hk : c.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app H ≫ k)
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u))
    (φ' : StackInGroupoids.Hom (conormalTranslationQuotient d').X (twoFibreProductStack π v))
    (hφ : Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅
      (conormalTranslationQuotient d).toBase))
    (hφ' : Nonempty (φ' ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅
      (conormalTranslationQuotient d').toBase))
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    {ad : Arrow (Sheaf (J.over sliceObject(F, u, U)) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over sliceObject(F, v, V)) AddCommGrpCat.{1})}
    {pH : Points(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, H, ad.left)}
    {pE : Points(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, E, ad.right)}
    {pH' : Points(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, H', ad'.left)}
    {pE' : Points(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, E', ad'.right)}
    (addH : PointsAdd(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, H, pH))
    (addE : PointsAdd(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, E, pE))
    (addH' : PointsAdd(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, H', pH'))
    (addE' : PointsAdd(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, E', pE'))
    (natural : PointsMap(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, d, ad, pH, pE))
    (natural' :
      PointsMap(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, d', ad', pH', pE'))
    (s : abelianQuotientStack (J.over sliceObject(F, u, U)) ad.left ad.right ad.hom ⟶
      (Over.forget sliceObject(F, u, U)).op.toPseudofunctor.comp P)
    (s' : abelianQuotientStack (J.over sliceObject(F, v, V)) ad'.left ad'.right ad'.hom ⟶
      (Over.forget sliceObject(F, v, V)).op.toPseudofunctor.comp P)
    (along : ChartForwardAlong F hF hStk P π u d φ n ad pH pE s)
    (along' : ChartForwardAlong F hF hStk P π v d' φ' n ad' pH' pE' s')
    (comparable :
      ∀ (b₀ : (map (schemeStackMap h)).obj
          (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
        (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)),
      let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
      let wu := slicePoint(F, u, U)
      let wv := slicePoint(F, v, V)
      ∀ (τ : abelianQuotientStack (J.over (C.obj wv)) ad'.left ad'.right ad'.hom ⟶
          (Over.map (chartSliceArrow F hF hStk u v h cell b₀)).op.toPseudofunctor.comp
            (abelianQuotientStack (J.over (C.obj wu)) ad.left ad.right ad.hom))
        (_ : IsTransposedChartPush (U := U) (V := V) F (chartSliceArrow F hF hStk u v h cell b₀) wu.fiber.2 wv.fiber.2
          (specMap h H H' k) (specMap h E E' f) pH pE pH' pE' τ)
        (change : (Over.map (chartSliceArrow F hF hStk u v h cell b₀)).op.toPseudofunctor.comp
            ((Over.forget (C.obj wu)).op.toPseudofunctor.comp P) ⟶
          (Over.forget (C.obj wv)).op.toPseudofunctor.comp P),
        (∀ Z : Over (C.obj wv), (change.app ⟨op Z⟩).toFunctor = 𝟭 _) →
        (∀ {Z W : Over (C.obj wv)} (r : Z ⟶ W) (x : P.obj ⟨op W.left⟩),
          HEq ((change.naturality r.op.toLoc).hom.toNatTrans.app x)
            (𝟙 ((P.map r.left.op.toLoc).toFunctor.obj x))) →
        Nonempty (τ ≫ ((Over.map (chartSliceArrow F hF hStk u v h cell b₀)).op.toPseudofunctor.whiskerLeft s ≫ change) ≅ s')) :
    ∀ g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor,
      conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g' →
      Nonempty (g' ≫ φ ≅ φ' ≫ normalFibreRestriction π u v h cell.symm) := by
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  refine fun g' hg' => ?_
  obtain ⟨b₀⟩ := exists_toUniversalPoint (((schemeStackMap h).app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩)
  have key := fun j hj => exists_transposedChartPush (U := U) (V := V) F j _ _ h hj d d' f k comm
    pH pE pH' pE' addH addE addH' addE' natural natural'
  obtain ⟨τ, hτ⟩ := key _ (chartSliceArrow_base F hF hStk u v h cell b₀)
  obtain ⟨change, hc, hc'⟩ := exists_sliceRestrictionComparison
    (chartSliceArrow F hF hStk u v h cell b₀) P
  exact chartForwardAlong_square F hF hStk site P π u v h cell d d' hH hH' f k comm c hf hk n φ φ'
    hφ hφ' b₀ s s' along along' τ hτ change hc hc' (comparable b₀ τ hτ change hc hc') g' hg'

end HodgeAtoms.Stack.CotangentLocal
