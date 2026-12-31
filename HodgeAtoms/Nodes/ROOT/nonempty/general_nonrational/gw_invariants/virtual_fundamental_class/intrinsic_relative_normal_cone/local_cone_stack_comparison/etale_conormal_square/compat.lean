module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.absolute_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.compat_core

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen degree-zero comparison map does not depend on the written flatness proof. -/
private theorem flatDegreeZeroChoice_eq_of_inst {X Y : Scheme.{0}} (r : Y ⟶ X) [Flat r]
    (h h' : Flat r)
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing X)))]
    [locY : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X ((DerivedCategory.homologyFunctor _ 0).obj K))
    (b : uliftModulePresheaf.{1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y ((DerivedCategory.homologyFunctor _ 0).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L) :
    ((@flatSchemeDegreeZeroComparison X Y r h locX locY K L A B
        a b).choose_spec.choose_spec μ).exists.choose =
      ((@flatSchemeDegreeZeroComparison X Y r h' locX locY K L A B
        a b).choose_spec.choose_spec μ).exists.choose := by
  have e : h = h' := Subsingleton.elim _ _
  subst e
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The same, for cotangent objects, models and maps named by variables. -/
@[blueprint "smoothChartAbsoluteMap_baseChange_of_eq"]
theorem smoothChartAbsoluteMap_baseChange_of_eq
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (r : P' ⟶ P) [Flat r]
    (hP : IsDeligneMumford (schemeStack P)) (hP' : IsDeligneMumford (schemeStack P'))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hpp : p' = schemeStackMap r ≫ p)
    (hp' : IsRepresentableWith (fun _ _ _ => True) p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject
        hP hS)))
    (model' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P' ((DerivedCategory.homologyFunctor _ 0).obj ((RelativeDmCotangentPresentation.ofSmoothAtlas
        (f := p')
          hP' hS a).cotangentObject hP' hS)))
    (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (SmallRing P))))
    (L' : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (SmallRing P'))))
    (hL : L = ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject
        hP hS))
    (hL' : L' = ((RelativeDmCotangentPresentation.ofSmoothAtlas
        (f := p')
          hP' hS a).cotangentObject hP' hS))
    (modelL : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L))
    (modelL' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P' ((DerivedCategory.homologyFunctor _ 0).obj L'))
    (hmodel : HEq modelL model) (hmodel' : HEq modelL' model')
    (μ : (@dmStackDerivedPullback (schemeStack P) (schemeStack P')
      (schemeStackMap r) hP hP' locP locP').obj L ⟶ L')
    (comm : schemeStackMap r ≫ p ≅ p' ≫ 𝟙 S.toSchPseudofunctor)
    (hμ : HEq μ (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S
      hP hP' hS hS p p' (schemeStackMap r) (𝟙 S.toSchPseudofunctor) comm
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a)
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a)
      locP locP').val)
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Ω')
    (hm : m = ((@flatSchemeDegreeZeroComparison P P' r inferInstance locP locP' L L' Ω Ω'
      modelL modelL').choose_spec.choose_spec μ).exists.choose) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    haveI : r.IsOver (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
    (Scheme.Modules.pullback r).map (smoothChartAbsoluteMap hS p hP hp a Ω model) ≫ m =
      TauCeti.AlgebraicGeometry.cotangentMap (ULift.{0} ℤ) r ≫ smoothChartAbsoluteMap hS p' hP' hp' a Ω' model' := by
  subst hpp
  subst hL hL'
  obtain rfl := eq_of_heq hmodel
  obtain rfl := eq_of_heq hmodel'
  have hμ' := (eq_of_heq hμ).trans (smoothChartRelativeComparison_def hS p r hP hP' _ a comm).symm
  subst hμ'
  have hm' := hm.trans (flatDegreeZeroChoice_eq_of_inst r inferInstance ‹Flat r› _ _ Ω Ω' _ _ _)
  subst hm'
  exact smoothChartAbsoluteMap_baseChange hS p r hP hP' hp _ hp' a comm Ω Ω' _ _

end HodgeAtoms.Stack
