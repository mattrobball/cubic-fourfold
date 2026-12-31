module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlong
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPush
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSquareOfPoints
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Chart maps represented along comparable slice maps form the square of a
change of charts, for every transition of the two conormal quotients. -/
theorem chartForwardAlong_square {Base U V : Scheme.{0}}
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
    (b₀ : (map (schemeStackMap h)).obj
        (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck))
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    {ad : Arrow (Sheaf (J.over sliceObject(F, u, U)) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over sliceObject(F, v, V)) AddCommGrpCat.{1})}
    {pH : Points(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, H, ad.left)}
    {pE : Points(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, E, ad.right)}
    {pH' : Points(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, H', ad'.left)}
    {pE' : Points(F, V, sliceObject(F, v, V), slicePoint(F, v, V).fiber.2, E', ad'.right)}
    (s : abelianQuotientStack (J.over sliceObject(F, u, U)) ad.left ad.right ad.hom ⟶
      (Over.forget sliceObject(F, u, U)).op.toPseudofunctor.comp P)
    (s' : abelianQuotientStack (J.over sliceObject(F, v, V)) ad'.left ad'.right ad'.hom ⟶
      (Over.forget sliceObject(F, v, V)).op.toPseudofunctor.comp P)
    (along : ChartForwardAlong F hF hStk P π u d φ n ad pH pE s)
    (along' : ChartForwardAlong F hF hStk P π v d' φ' n ad' pH' pE' s') :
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
      Nonempty (τ ≫ ((Over.map (chartSliceArrow F hF hStk u v h cell b₀)).op.toPseudofunctor.whiskerLeft s ≫ change) ≅ s') →
    ∀ g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient d).X.toSchPseudofunctor,
      conormalQuotientTransitionModel d d' h (specMap h H H' k) (specMap h E E' f) g' →
      Nonempty (g' ≫ φ ≅ φ' ≫ normalFibreRestriction π u v h cell.symm) := by
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  refine fun τ hτ change hs hn hι g' hg' => ?_
  obtain ⟨ι₀⟩ := hι
  obtain ⟨hφ⟩ := hφ
  obtain ⟨hφ'⟩ := hφ'
  obtain ⟨G, m, z, hm, rfl, rfl, hz, hα⟩ := along.realizes
  obtain ⟨G', m', z', _, rfl, rfl, hz', hβ⟩ := along'.realizes
  have : ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1} ⋙
      (cotangentBigFlatSiteEquivalence F).inverse) ⋙
        (cotangentBigFlatSiteEquivalence F).functor).Faithful := by
    have := sliceExtensionTotalComparison_isEquivalence F
    have : (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck).IsEquivalence :=
      (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_functor
    infer_instance
  have key := fun hj => transposedChartPush_geometric (U := U) (V := V) F site _ _ _ h
    hj hH hH' d d' f k comm τ G.functor G'.functor m m' hτ
    (exists_conormalChangePushforward d d' h hH hH' f k c hf hk).choose
    (exists_conormalChangePushforward d d' h hH hH' f k c hf hk).choose_spec.some
  obtain ⟨κ, hκ⟩ := key (chartSliceArrow_base F hF hStk u v h cell b₀)
  exact chartForwardSquare_of_points d d' h hH hH' f k c hf hk π u v cell φ φ' hφ hφ' F site P n
    ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1} ⋙
      (cotangentBigFlatSiteEquivalence F).inverse) ⋙ (cotangentBigFlatSiteEquivalence F).functor)
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1})
    (Functor.isoWhiskerLeft (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1})
      (cotangentBigFlatSiteEquivalence F).counitIso) hm _ b₀ _
    (chartSliceArrow_eq F hF hStk u v h cell b₀) s s' τ
    change hs hn ι₀ G.functor G'.functor z z' hα hβ κ
    (fun x => (congrArg (fun p => _ ≫ p) (hz' x)).trans ((hκ x).trans (hz _).symm)) g' hg'

end HodgeAtoms.Stack.CotangentLocal
