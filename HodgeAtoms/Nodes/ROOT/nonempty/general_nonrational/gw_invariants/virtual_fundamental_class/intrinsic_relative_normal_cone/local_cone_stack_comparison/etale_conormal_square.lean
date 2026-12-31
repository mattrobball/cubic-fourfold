module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_of_compatible_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.compat

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem assembly_general {P U P' U' : Scheme.{u}} (r : P' ⟶ P) (i : U ⟶ P)
    (i' : U' ⟶ P') (g : U' ⟶ U) (w : g ≫ i = i' ≫ r) {N : U.Modules} {N' : U'.Modules}
    {A Ω : P.Modules} {A' Ω' : P'.Modules} (d : N ⟶ (Scheme.Modules.pullback i).obj A)
    (d' : N' ⟶ (Scheme.Modules.pullback i').obj A') (κ : (Scheme.Modules.pullback g).obj N ⟶ N')
    (c : (Scheme.Modules.pullback r).obj A ⟶ A') (t : A ⟶ Ω) (t' : A' ⟶ Ω')
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Ω')
    (hord : (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map (𝟙 A)) ≫
      (Scheme.Modules.pullbackComp g i).hom.app A ≫
      (Scheme.Modules.pullbackCongr w).hom.app A ≫
      (Scheme.Modules.pullbackComp i' r).inv.app A ≫
      (Scheme.Modules.pullback i').map c = κ ≫ d')
    (h : (Scheme.Modules.pullback r).map t ≫ m = c ≫ t') :
    (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr w).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' r).inv.app Ω ≫
      (Scheme.Modules.pullback i').map m = κ ≫ d' ≫ (Scheme.Modules.pullback i').map t' := by
  have h1 := (Scheme.Modules.pullbackComp g i).hom.naturality t
  have h2 := (Scheme.Modules.pullbackCongr w).hom.naturality t
  have h3 := (Scheme.Modules.pullbackComp i' r).inv.naturality t
  simp only [Functor.comp_map] at h1 h3
  have hm := congrArg (Scheme.Modules.pullback i').map h
  rw [Functor.map_comp, Functor.map_comp] at hm
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hord
  rw [Functor.map_comp, Category.assoc, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, hm,
    ← Category.assoc κ, ← hord]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem square_assembly {P U P' U' : Scheme.{0}} (r : P' ⟶ P)
    [P.Over (Spec (.of (ULift.{0} ℤ)))] [P'.Over (Spec (.of (ULift.{0} ℤ)))]
    [r.IsOver (Spec (.of (ULift.{0} ℤ)))]
    (i : U ⟶ P) [IsClosedImmersion i] (i' : U' ⟶ P') [IsClosedImmersion i']
    (g : U' ⟶ U) (sq : IsPullback i' g r i) (Ω : P.Modules) (Ω' : P'.Modules)
    (t : P.relativeDifferentials (ULift.{0} ℤ) ⟶ Ω)
    (t' : P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ω')
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Ω')
    (htcompat : (Scheme.Modules.pullback r).map t ≫ m =
      TauCeti.AlgebraicGeometry.cotangentMap (ULift.{0} ℤ) r ≫ t') :
    (Scheme.Modules.pullback g).map ((ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i)).choose ≫
        (Scheme.Modules.pullback i).map t) ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' r).inv.app Ω ≫
      (Scheme.Modules.pullback i').map m =
    conormalCartesianMap sq ≫ (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose ≫
      (Scheme.Modules.pullback i').map t' := by
  have hord := conormalDifferentialOfCompatibleDerivations sq
    (𝟙 (P.relativeDifferentials (ULift.{0} ℤ)))
    (TauCeti.AlgebraicGeometry.cotangentMap (ULift.{0} ℤ) r) (fun W x =>
      TauCeti.AlgebraicGeometry.cotangentMap_app_pullbackSections_d (ULift.{0} ℤ) r W x)
  exact assembly_general r i i' g sq.w.symm _ _ (conormalCartesianMap sq) _ t t' m hord htcompat

/-- Compatibility of the chosen conormal differentials with an étale cartesian base change
of the ambient scheme over the same stack: for `r : P' ⟶ P` étale and `p' = r ≫ p`, the
differential of `conormalDifferentialOnSmoothCharts` for `(p, i, Ω)`, pulled back along the
cartesian square and transported by the degree-zero comparison `m` of the descended
cotangent map of `r`, equals the conormal cartesian map followed by the differential for
`(p', i', Ω')`. The cotangent objects, differentials and maps are named by variables with
defining equations. -/
theorem etaleConormalSquare
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P U P' U' : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (r : P' ⟶ P) [Etale r]
    (hP : IsDeligneMumford (schemeStack P)) (hP' : IsDeligneMumford (schemeStack P'))
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hpp : p' = schemeStackMap r ≫ p)
    (smooth' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (hp' : IsRepresentableWith (fun _ _ _ => True) p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (i : U ⟶ P) [IsClosedImmersion i] (i' : U' ⟶ P') [IsClosedImmersion i']
    (g : U' ⟶ U) (sq : IsPullback i' g r i)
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
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (hd : d = (@conormalDifferentialOnSmoothCharts S hS P U p hP smooth hp a locP
      i _ Ω model).choose)
    (d' : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ω')
    (hd' : d' = (@conormalDifferentialOnSmoothCharts S hS P' U'
      p' hP' smooth' hp' a locP'
      i' _ Ω' model').choose)
    (μ : (@dmStackDerivedPullback (schemeStack P) (schemeStack P')
      (schemeStackMap r) hP hP' locP locP').obj L ⟶ L')
    (comm : schemeStackMap r ≫ p ≅ p' ≫ 𝟙 S.toSchPseudofunctor)
    (hcomm : HEq comm (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
      (a := (schemeStack P').toSchPseudofunctor) (b := S.toSchPseudofunctor)
      (schemeStackMap r ≫ p)).symm)
    (hμ : HEq μ (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S
      hP hP' hS hS p p' (schemeStackMap r) (𝟙 S.toSchPseudofunctor) comm
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a)
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a)
      locP locP').val)
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Ω')
    (hm : m = ((@flatSchemeDegreeZeroComparison P P' r inferInstance locP locP' L L' Ω Ω'
      modelL modelL').choose_spec.choose_spec μ).exists.choose) :
    (Scheme.Modules.pullback g).map d ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' r).inv.app Ω ≫
      (Scheme.Modules.pullback i').map m =
    conormalCartesianMap sq ≫ d' := by
  letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  haveI : r.IsOver (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.hom_ext _ _⟩
  have h1 := hd.trans (conormalDifferentialOnSmoothCharts_factor hS p hP smooth hp a i Ω model)
  have h2 := hd'.trans
    (conormalDifferentialOnSmoothCharts_factor hS p' hP' smooth' hp' a i' Ω' model')
  rw [h1, h2]
  exact square_assembly r i i' g sq Ω Ω' _ _ m
    (smoothChartAbsoluteMap_baseChange_of_eq hS p r hP hP' hp p' hpp hp' a Ω Ω' model model'
      L L' hL hL' modelL modelL' hmodel hmodel' μ comm hμ m hm)

end HodgeAtoms.Stack
