module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- For an étale cartesian base change of the ambient scheme, the degree-zero comparison of
the descended cotangent map is an isomorphism and carries the pulled-back conormal differential
to the conormal differential of the base change. -/
theorem normalConeTangentEtaleComparison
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
    IsIso m ∧
    (Scheme.Modules.pullback g).map d ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' r).inv.app Ω ≫
      (Scheme.Modules.pullback i').map m =
    conormalCartesianMap sq ≫ d' := by
  refine ⟨?_, etaleConormalSquare hS p r hP hP' smooth hp p' hpp smooth' hp' a i i' g sq
    Ω Ω' model model' L L' hL hL' modelL modelL' hmodel hmodel' d hd d' hd' μ comm hcomm hμ
    m hm⟩
  have hrep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap r) :=
    schemeStackMap_representableEtale r
  subst hpp hL hL'
  have hcomm' := eq_of_heq hcomm
  subst hcomm'
  have hμ' := eq_of_heq hμ
  have hμiso : IsIso μ := by
    rw [hμ']
    exact @relativeDmCotangent_etale_isIso _ _ _ _ _ _ _ (schemeStackMap r) hrep _ _ _ _
  rw [hm]
  exact @flatSchemeDegreeZeroComparisonIsIso P P' r inferInstance locP locP' _ _ Ω Ω'
    modelL modelL'
    (@relativeDmCotangent_cohomology_isQuasicoherent _ _ _ _ hP hS _ 0)
    (@relativeDmCotangent_cohomology_isQuasicoherent _ _ _ _ hP' hS _ 0) μ hμiso

end HodgeAtoms.Stack
