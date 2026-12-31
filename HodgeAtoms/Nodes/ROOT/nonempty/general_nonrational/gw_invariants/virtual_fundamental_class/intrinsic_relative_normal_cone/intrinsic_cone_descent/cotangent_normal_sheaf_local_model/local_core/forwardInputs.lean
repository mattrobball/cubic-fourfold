module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCoefficients

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.both

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartForwardPicard

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardEquivariant

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardModuleLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartForwardPicard_of_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangePushforward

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
theorem chartForwardScalarLift {Base : Scheme.{0}}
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
    let quotientAction := fun c : Chart =>
      quotientScalarAction (ground c) (dQC c) (D c).choose_spec.choose_spec.1
    let O := site.structureSheafAsSmall.{0,1,1}
    let Fl := SheafOfModules.{1} (ringCatSheaf O)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let K := (DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0,1,1}))).obj
        (op (A.cotangentObject hDM hS))
    let Krep : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage K
    let trunc := (goodTruncationArrow Fl).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let P := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let n := normalSmallData.2.2.1.functor ⋙
      totalStackComparison (e.functor.op.toPseudofunctor.comp P) ⋙ coGrothendieckPrecomp e.functor P
    ∀ (c : Chart) (φ : (Q c).X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} π (source c)),
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π (source c) ≅ (Q c).toBase) →
      ChartForwardLinearModel F hF hStk site trunc π (source c) (dQC c) φ n →
      ∃ M : HodgeAtoms.Cones.EquivariantMorphism (quotientAction c)
        (action.pullback (source c) (schemeStackMap (ground c)) (baseOver c)), M.φ = φ := by
  intro Xover X normalSmallData N π action Chart Z q sameScheme ground source baseOver D dQC Q
    quotientAction O Fl v K Krep trunc t J P e n c φ hs H
  obtain ⟨σ⟩ := hs
  have hact : action = normalModuleActionOfTotal F hF hStk site trunc N π
      normalSmallData.2.2.1 normalSmallData.2.2.2 :=
    normalAction_eq_normalModuleActionOfTotal F hF hStk site hDM S hS _smoothS _finiteS p
      _finiteX _pOver _relativeDM A charts _joint a
  rw [hact]
  exact chartForwardModuleLift F hF hStk site trunc N π normalSmallData.2.2.1
    normalSmallData.2.2.2 (ground c) (source c) (baseOver c) (dQC c)
    (D c).choose_spec.choose_spec.1 φ σ H

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardLinearFamily {Base : Scheme.{0}}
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
    let Chart := RelativeConeEmbeddingChart p
    let D := fun c : Chart => chartCoefficients hS a c
    let dQC := fun c : Chart => (D c).choose_spec.choose
    let Q (chart : Chart) := conormalTranslationQuotient (dQC chart)
    let O := site.structureSheafAsSmall.{0,1,1}
    let Fl := SheafOfModules.{1} (ringCatSheaf O)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let K := (DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0,1,1}))).obj
        (op (A.cotangentObject hDM hS))
    let Krep : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage K
    let trunc := (goodTruncationArrow Fl).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let P := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let n := normalSmallData.2.2.1.functor ⋙
      totalStackComparison (e.functor.op.toPseudofunctor.comp P) ⋙ coGrothendieckPrecomp e.functor P
    ∃ φ : ∀ c : Chart, (Q c).X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} π c.toSource,
    (∀ c : Chart, Nonempty (φ c ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π c.toSource ≅ (Q c).toBase)) ∧
    (∀ c : Chart, ChartForwardLinearModel F hF hStk site trunc π c.toSource (dQC c) (φ c) n) ∧
    (∀ chart : Chart, ∀ T, ((φ chart).app T).toFunctor.IsEquivalence) ∧
    (∀ c : Chart, ChartForwardPicard F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a c
      (φ c ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} π c.toSource)) ∧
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
    let c := specMap h (E u) (E v) dM
    let tangent := specMap h (G u) (G v) dG
    ∃ g : (Q v).X.toSchPseudofunctor ⟶ (Q u).X.toSchPseudofunctor,
      Nonempty (conormalQuotientTransitionModel (d u) (d v) h tangent c g) ∧
      Nonempty (g ≫ φ u ≅
        φ v ≫ normalFibreRestriction π u.toSource v.toSource h k.sourceCell.symm) := by
  have hp := chartForwardPresentation_over F
    (normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts
      _joint a).2.1 _
    (normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts
      _joint a).2.2.1
    (normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts
      _joint a).2.2.2
  have hn := hp.1
  choose φ hφ hb hl data using fun c : RelativeConeEmbeddingChart p =>
    exists_chartForwardData F hF hStk site hDM hS p A a c _
      (chartCoefficients hS a c).choose_spec.choose_spec.1
      (chartCoefficients hS a c).choose_spec.choose_spec.2 _ rfl _ _ hn hp.2.2
  have hφ' : ∀ (c : RelativeConeEmbeddingChart p) (T : Scheme.{0}),
      ((φ c).app ⟨op T⟩).toFunctor.IsEquivalence := fun c =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 (hφ c)
  refine ⟨φ, hb, hl, fun c T => hφ' c T.as.unop, fun c => chartForwardPicard_of_normalized F hF hStk site hDM S hS _smoothS
    _finiteS p _finiteX _pOver _relativeDM A charts _joint a c (φ c) (data c), ?_⟩
  refine fun u v k dG hG onQC h₁ h₂ => ?_
  obtain ⟨g, hg⟩ := exists_conormalChangePushforward _ _ k.ambient.chartMap
    (chartCoefficients hS a u).choose_spec.choose_spec.1
    (chartCoefficients hS a v).choose_spec.choose_spec.1 _ dG onQC h₁ h₂
  exact ⟨g, hg, chartForwardData_square F hF hStk site hDM hS p A a u v k _ _
    (chartCoefficients hS a u).choose_spec.choose_spec.1
    (chartCoefficients hS a v).choose_spec.choose_spec.1
    (chartCoefficients hS a u).choose_spec.choose_spec.2
    (chartCoefficients hS a v).choose_spec.choose_spec.2 dG hG _ rfl _ _ (φ u) (φ v) (hb u) (hb v)
    (data u) (data v) onQC h₁ h₂ g hg.some⟩

end CotangentLocal
end HodgeAtoms.Stack
