module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_conormal_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- Every degree-zero relative cotangent model for a smooth representable scheme map
admits a conormal differential and smooth-chart cotangent identifications satisfying
`IsSmoothChartConormalCompatible`. -/
@[blueprint "exists_smooth_chart_conormal_compatible"]
theorem existsSmoothChartConormalCompatible
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS))) :
    ∃ (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
      (chartIso : RelativeAmbientCotangentCharts p Ω),
      IsSmoothChartConormalCompatible hS p hP a i Ω model d chartIso := by
  have hd := @conormalDifferentialOnSmoothCharts S hS P U p hP hSmooth hp a locP i _ Ω model
  let chartIso : RelativeAmbientCotangentCharts p Ω :=
    ⟨fun R V eV v hv Q _ chart hchart r s er es =>
      (hd.choose_spec R V eV v hv Q chart hchart r s er es).choose⟩
  refine ⟨hd.choose, chartIso, ?_⟩
  refine ⟨fun R V eV v hv Q _ chart hchart r s er es => ?_⟩
  have hchartSpec := (hd.choose_spec R V eV v hv Q chart hchart r s er es).choose_spec
  refine ⟨(algebraicSpace_isDeligneMumford
    (AlgSpace.ofScheme.obj V)).isAlgebraicStack.nonempty_smoothAtlas.some, ?_⟩
  exact ⟨hchartSpec.choose, hchartSpec.choose_spec.1, hchartSpec.choose_spec.2.1,
    hchartSpec.choose_spec.2.2⟩

end HodgeAtoms.Stack
