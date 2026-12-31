module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalSmall

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal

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

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
def normalAction {Base : Scheme.{0}}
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
    HodgeAtoms.Cones.PointedContractingA1Action X N π Xover.toBase := by
  let Xover := StackOver.ofSlice F hF hStk
  let X := Xover.X
  let O := site.structureSheafAsSmall.{0, 1, 1}
  let Fl := SheafOfModules.{1} (ringCatSheaf O)
  let cot := A.cotangentObject hDM hS
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
  let K := (DmStackDualComplex F hF hStk site hDM v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op cot)
  let Krep : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage K
  let trunc := (goodTruncationArrow Fl).obj Krep
  let normalSmallData := normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
  let N := normalSmallData.1
  let π := normalSmallData.2.1
  let m := normalSmallData.2.2.1
  let h := normalSmallData.2.2.2
  exact normalModuleActionOfTotal F hF hStk site trunc N π m h

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem nonempty_normalAction {Base : Scheme.{0}}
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
    HodgeAtoms.Cones.PointedContractingA1Action X N π Xover.toBase := by
  exact ⟨normalAction F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a⟩

end CotangentLocal
end HodgeAtoms.Stack
