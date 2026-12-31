module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_homology_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_chart_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_pullback_normalized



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
set_option backward.isDefEq.respectTransparency false in
theorem chartSmoothPullback_normalized {U P : Scheme.{u}} (i : U ⟶ P)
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
      isChartEtaleModuleComparison U N G rU (𝟙 G) ∧
      isChartModulePullbackMap i Ω E G rP rU μ.hom ∧ isChartSmoothEnd g L G μ.hom e := by
  intro hP hU A L E g D N G rP
  have hc := smoothSchemeChartSmooth hS p hP hp (hS.diagonal P p) a
  have hE := smoothChartHomologyFiniteLocallyFree hS p hP hp a hc
  obtain ⟨θ, hθ⟩ := exists_chartEtaleComparison P Ω E hE rP
  obtain ⟨rU, μ, hr, hm⟩ := exists_chartPullbackModel_normalized i Ω hΩ E rP θ hθ
  obtain ⟨e, he⟩ := exists_chartSmoothEnd g L G
    (smoothChartCotangentHomologyVanishes A hP hS hc) hE μ
  exact ⟨rU, μ, e, hr, hm, he⟩

end HodgeAtoms.Stack
