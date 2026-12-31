module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_homology_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_homology_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_chart_smooth

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- For a smooth representable ambient morphism, the chosen Zariski model
identifies the derived pullback of its relative cotangent object with the
native realization of the ordinary pullback, with both normalizations. -/
theorem chartSmoothPullbackModel {U P : Scheme.{u}} (i : U ⟶ P)
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))]
    [locU : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (Ω : P.Modules) (hΩ : Ω.IsQuasicoherent) :
    let hP : IsDeligneMumford (schemeStack P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    let E := (DerivedCategory.homologyFunctor _ 0).obj L
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let D := Sheaf.ringedToposTotalLeftPullback _ _ g
    let N := (Scheme.Modules.pullback i).obj Ω
    let G := (normalChartEtaleModule U).obj N
    ∀ rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P E,
    ∃ (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U G)
      (μ : (Sheaf.modulePullback.{u+1} _ _ g).obj E ≅ G)
      (e : D.obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G),
      isChartModulePullbackMap i Ω E G rP rU μ.hom ∧ isChartSmoothEnd g L G μ.hom e := by
  intro hP hU A L E g D N G rP
  have hc := smoothSchemeChartSmooth hS p hP hp (hS.diagonal P p) a
  have hE := smoothChartHomologyFiniteLocallyFree hS p hP hp a hc
  obtain ⟨θ, hθ⟩ := exists_chartEtaleComparison P Ω E hE rP
  let B := (Sheaf.modulePullback.{u+1} _ _ g).obj E
  obtain ⟨_, t, _, _⟩ := exists_chartPullbackModel i Ω hΩ E B rP θ hθ (𝟙 B) (by infer_instance)
  let μ : B ≅ G := t.symm
  obtain ⟨rU, _, _, hm⟩ := exists_chartPullbackModel i Ω hΩ E G rP θ hθ μ.hom μ.isIso_hom
  obtain ⟨e, he⟩ := exists_chartSmoothEnd g L G
    (smoothChartCotangentHomologyVanishes A hP hS hc) hE μ
  exact ⟨rU, μ, e, hm, he⟩

end HodgeAtoms.Stack
