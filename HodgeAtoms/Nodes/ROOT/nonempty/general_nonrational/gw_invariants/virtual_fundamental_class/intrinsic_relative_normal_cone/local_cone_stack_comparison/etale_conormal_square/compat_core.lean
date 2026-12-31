module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.absolute_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.degree_zero_square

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
/-- The chosen absolute maps commute with the degree-zero comparison of a flat `r`. -/
@[blueprint "smoothChartAbsoluteMap_baseChange"]
theorem smoothChartAbsoluteMap_baseChange
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P P' : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (r : P' ⟶ P) [Flat r]
    (hP : IsDeligneMumford (schemeStack P)) (hP' : IsDeligneMumford (schemeStack P'))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hp' : IsRepresentableWith (fun _ _ _ => True) p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (comm : schemeStackMap r ≫ p ≅ p' ≫ 𝟙 S.toSchPseudofunctor)
    (Ω : P.Modules) (Ω' : P'.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (model' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P' ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a).cotangentObject hP' hS))) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    haveI : r.IsOver (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
    (Scheme.Modules.pullback r).map (smoothChartAbsoluteMap hS p hP hp a Ω model) ≫
        ((flatSchemeDegreeZeroComparison r _ _ Ω Ω' model model').choose_spec.choose_spec
            (smoothChartRelativeComparison hS p r hP hP' p' a comm)).exists.choose =
      TauCeti.AlgebraicGeometry.cotangentMap (ULift.{0} ℤ) r ≫ smoothChartAbsoluteMap hS p' hP' hp' a Ω' model' := by
  refine (smoothChartAbsoluteComparison_square hS p r hP hP' p' a comm).elim fun ηZ h =>
    h.elim fun δ hsq => ?_
  have h1 := smoothChartAbsoluteMap_app hS p hP hp a Ω model
  have h2 := smoothChartAbsoluteMap_app hS p' hP' hp' a Ω' model'
  have key := flatDegreeZero_absolute_square r hP hP'
    (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ))))
    ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)
    ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a).cotangentObject hP' hS)
    Ω Ω' model model' (smoothChartAbsoluteComparison hS p hP a)
    (smoothChartAbsoluteComparison hS p' hP' a)
    (smoothChartRelativeComparison hS p r hP hP' p' a comm) hsq
  have key2 := key (smoothChartAbsoluteMap hS p hP hp a Ω model)
    (smoothChartAbsoluteMap hS p' hP' hp' a Ω' model')
  have key3 := key2 h1
  have key4 := key3 h2
  exact key4

end HodgeAtoms.Stack
