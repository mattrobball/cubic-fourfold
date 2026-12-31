module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public meta import HodgeAtoms.Blueprint.Attr

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- The conormal differential chosen by `conormalDifferentialOnSmoothCharts` for any
degree-zero cotangent model of a smooth representable scheme map satisfies the
smooth-chart conormal differential law. -/
@[blueprint "conormal_differential_choose_law"]
theorem isSmoothChartConormalDifferential_choose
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
    IsSmoothChartConormalDifferential hS p hP a i Ω model
      (conormalDifferentialOnSmoothCharts hS p hP hSmooth hp a i Ω model).choose := by
  have hd := conormalDifferentialOnSmoothCharts hS p hP hSmooth hp a i Ω model
  refine ⟨fun R V eV v hv Q _ chart hchart r s er es => ?_⟩
  have hs := (hd.choose_spec R V eV v hv Q chart hchart r s er es).choose_spec
  exact ⟨_, (algebraicSpace_isDeligneMumford
    (AlgSpace.ofScheme.obj V)).isAlgebraicStack.nonempty_smoothAtlas.some,
    ⟨hs.choose, hs.choose_spec.1, hs.choose_spec.2.1, hs.choose_spec.2.2⟩⟩

end HodgeAtoms.Stack
