module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCoefficients

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.both

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartForwardComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.transport_units
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

/- The map of relative spectra over `h` given by a module map `h^* E ⟶ E'`. -/
set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem nonempty_chartEquiv {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    Nonempty <|
    let Xover := StackOver.ofSlice F hF hStk
    let X := Xover.X
    let normalSmallData := normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    let N := normalSmallData.1
    let π := normalSmallData.2.1
    let action := normalAction F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    let Chart := RelativeConeEmbeddingChart p
    let Z (chart : Chart) := normalSheafChartEtaleObject chart
    let q (chart : Chart) : AsSmall.{1} F.CoGrothendieck :=
      ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj (Z chart)
    let sameScheme (chart : Chart) : (AsSmall.down.obj (q chart)).base.left = chart.U :=
      ((Z chart).toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let ground (chart : Chart) : chart.U ⟶ Base :=
      eqToHom (sameScheme chart).symm ≫ (AsSmall.down.obj (q chart)).base.hom
    let source (c : Chart) : (schemeStack c.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      c.toSource
    let baseOver := cotangentNormalBaseOver.{0,0} F hF hStk p
    let D := fun c : Chart => chartCoefficients hS a c
    let dQC := fun c : Chart => (D c).choose_spec.choose
    let Q (chart : Chart) := conormalTranslationQuotient (dQC chart)
    let quotientAction := fun c : Chart =>
      quotientScalarAction (ground c) (dQC c) (D c).choose_spec.choose_spec.1
    PSigma fun (α : ∀ chart : Chart, Bicategory.Equivalence (Q chart).X.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1, 0} π (source chart))) =>
    PSigma fun (equivariant : ∀ chart : Chart, HodgeAtoms.Cones.EquivariantMorphism (quotientAction chart)
        (action.pullback (source chart) (schemeStackMap (ground chart)) (baseOver chart))) =>
    (∀ chart : Chart, (equivariant chart).φ = (α chart).hom) ∧
    (∀ c : Chart, ChartForwardPicard F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a c
      ((equivariant c).φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π c.toSource)) ∧
    let d := dQC
    let G := fun c : Chart => (D c).choose
    let E (c : Chart) := @Scheme.Hom.conormal _ _ c.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)
    ∀ (u v : Chart) (k : NormalSheafChartChange p mapComp v u),
    let h := k.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h k.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion k.ambient.commutingSquare
    ∀ dG : (Scheme.Modules.pullback h).obj (G u).obj ⟶ (G v).obj,
    IsInducedCotangentTransition hS a u.i v.i h k.ambient.ambientMap u.toTarget v.toTarget
      u.smooth v.smooth k.ambient.overTarget k.ambient.commutingSquare (G u).obj (G v).obj dG →
    ∀ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk (d u)) ⟶ Arrow.mk (d v),
    onQC.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (E u) ≫ dM →
    onQC.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (G u) ≫ dG →
    let g := ((α v).hom ≫ normalFibreRestriction π u.toSource v.toSource h k.sourceCell.symm) ≫
      (α u).inv
    let c := specMap h (E u) (E v) dM
    let tangent := specMap h (G u) (G v) dG
    ConormalAtlasMarks (d u) (d v) h tangent c g (D v).choose_spec.choose_spec.1 := by
  let Chart := RelativeConeEmbeddingChart p
  let D := fun c : Chart => chartCoefficients hS a c
  obtain ⟨e, he, picard, natural⟩ := exists_chartForwardComparison F hF hStk site hDM S hS
    _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
  let α (c : Chart) := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    _ _ _ _ (e c).φ (he c)
  refine ⟨α, e, fun _ => rfl, picard, ?_⟩
  intro d G E u v k h dM dG hG onQC hleft hright
  obtain ⟨g, ⟨push⟩⟩ := exists_conormalChangePushforward (d u) (d v) h
    (D u).choose_spec.choose_spec.1 (D v).choose_spec.choose_spec.1 dM dG onQC hleft hright
  obtain ⟨square⟩ := natural u v k dG hG onQC hleft hright g push
  exact conormalAtlasMarks_of_square (d u) (d v) h _ _ g (D v).choose_spec.choose_spec.1
    push (α u) _ square

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
def chartEquiv {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let Xover := StackOver.ofSlice F hF hStk
    let X := Xover.X
    let normalSmallData := normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    let N := normalSmallData.1
    let π := normalSmallData.2.1
    let action := normalAction F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    let Chart := RelativeConeEmbeddingChart p
    let Z (chart : Chart) := normalSheafChartEtaleObject chart
    let q (chart : Chart) : AsSmall.{1} F.CoGrothendieck :=
      ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj (Z chart)
    let sameScheme (chart : Chart) : (AsSmall.down.obj (q chart)).base.left = chart.U :=
      ((Z chart).toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let ground (chart : Chart) : chart.U ⟶ Base :=
      eqToHom (sameScheme chart).symm ≫ (AsSmall.down.obj (q chart)).base.hom
    let source (c : Chart) : (schemeStack c.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      c.toSource
    let baseOver := cotangentNormalBaseOver.{0,0} F hF hStk p
    let D := fun c : Chart => chartCoefficients hS a c
    let dQC := fun c : Chart => (D c).choose_spec.choose
    let Q (chart : Chart) := conormalTranslationQuotient (dQC chart)
    PSigma fun (quotientAction : ∀ chart : Chart, HodgeAtoms.Cones.PointedContractingA1Action
        (schemeStack chart.U) (Q chart).X (Q chart).toBase (schemeStackMap (ground chart))) =>
    PSigma fun (α : ∀ chart : Chart, Bicategory.Equivalence (Q chart).X.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1, 0} π (source chart))) =>
    PSigma fun (equivariant : ∀ chart : Chart, HodgeAtoms.Cones.EquivariantMorphism (quotientAction chart)
        (action.pullback (source chart) (schemeStackMap (ground chart)) (baseOver chart))) =>
    ∀ chart : Chart, (equivariant chart).φ = (α chart).hom := by
  intro Xover X normalSmallData N π action Chart Z q sameScheme ground source baseOver D dQC Q
  let e := Classical.choice (nonempty_chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a)
  exact ⟨fun c => quotientScalarAction (ground c) (dQC c) (D c).choose_spec.choose_spec.1,
    e.1, e.2.1, e.2.2.1⟩

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartEquiv_quotientAction {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let Chart := RelativeConeEmbeddingChart p
    let Z (chart : Chart) := normalSheafChartEtaleObject chart
    let q (chart : Chart) : AsSmall.{1} F.CoGrothendieck :=
      ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj (Z chart)
    let sameScheme (chart : Chart) : (AsSmall.down.obj (q chart)).base.left = chart.U :=
      ((Z chart).toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let ground (chart : Chart) : chart.U ⟶ Base :=
      eqToHom (sameScheme chart).symm ≫ (AsSmall.down.obj (q chart)).base.hom
    let D := fun c : Chart => chartCoefficients hS a c
    let dQC := fun c : Chart => (D c).choose_spec.choose
    ∀ c : Chart, (chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a).1 c =
      quotientScalarAction (ground c) (dQC c) (D c).choose_spec.choose_spec.1 := by
  intro Chart Z q sameScheme ground D dQC c
  rfl

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartEquiv_marks {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let Chart := RelativeConeEmbeddingChart p
    let D := fun c : Chart => chartCoefficients hS a c
    let d := fun c : Chart => (D c).choose_spec.choose
    let G := fun c : Chart => (D c).choose
    let E (c : Chart) := @Scheme.Hom.conormal _ _ c.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)
    let π := (normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a).2.1
    let α := (chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a).2.1
    ∀ (u v : Chart) (k : NormalSheafChartChange p mapComp v u),
    let h := k.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h k.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion k.ambient.commutingSquare
    ∀ dG : (Scheme.Modules.pullback h).obj (G u).obj ⟶ (G v).obj,
    IsInducedCotangentTransition hS a u.i v.i h k.ambient.ambientMap u.toTarget v.toTarget
      u.smooth v.smooth k.ambient.overTarget k.ambient.commutingSquare (G u).obj (G v).obj dG →
    ∀ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk (d u)) ⟶ Arrow.mk (d v),
    onQC.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (E u) ≫ dM →
    onQC.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app (G u) ≫ dG →
    let g := ((α v).hom ≫ normalFibreRestriction π u.toSource v.toSource h k.sourceCell.symm) ≫
      (α u).inv
    let c := specMap h (E u) (E v) dM
    let tangent := specMap h (G u) (G v) dG
    ConormalAtlasMarks (d u) (d v) h tangent c g (D v).choose_spec.choose_spec.1 := by
  exact (Classical.choice (nonempty_chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a)).2.2.2.2

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartEquiv_picard {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) (c : RelativeConeEmbeddingChart p) :
    let data := normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    let e := chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    ChartForwardPicard F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a c
      ((e.2.2.1 c).φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} data.2.1 c.toSource) := by
  exact (Classical.choice (nonempty_chartEquiv F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a)).2.2.2.1 c

end CotangentLocal
end HodgeAtoms.Stack
