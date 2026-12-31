module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api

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
/-- Given the kernel and the normalized truncation, construct the conormal
end in any isomorphic coefficient module, including its pullback model. -/
theorem exists_chartConormalEnd_of_kernel {U P : Scheme.{u}} (i : U ⟶ P)
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (c : comparisonIdeal i ≅ M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let L := cotangentCochainComplexOfSheafMap.{u+1} g.structureMap
    let S := DerivedCategory.singleFunctor D 0
    ∀ (k : _), isChartCotangentKernelComparison i k →
    ∀ e : (τ.truncGE (-1)).obj (DerivedCategory.Q.obj L) ≅ (S.obj (comparisonIdeal i))⟦(1 : ℤ)⟧,
    isCotangentConormalTruncation.{u+1} g.structureMap e →
    ∃ (r : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
      (θ : (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅ M)
      (a : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
        (S.obj M)⟦(1 : ℤ)⟧),
      isChartEtaleModuleComparison U _ M r θ.hom ∧ isChartConormalEnd i I M r a := by
  intro hP hU D τ g L S k hk e he
  obtain ⟨rP, hrP⟩ := exists_chartEtaleModel P i.ker.sheaf inferInstance _ (Iso.refl _)
  obtain ⟨m, hm⟩ := exists_chartConormalModuleIso i k
  obtain ⟨r, θ, hθ, hr⟩ := exists_chartPullbackModel i i.ker.sheaf inferInstance _ M rP
    (Iso.refl _) hrP (m.hom ≫ c.hom) inferInstance
  let a := (τ.truncGE (-1)).mapIso (@schemeCotangentPresentationIso U P i I loc).symm ≪≫
    e ≪≫ (shiftFunctor (DerivedCategory D) (1 : ℤ)).mapIso (S.mapIso c)
  refine ⟨r, θ, a, hθ, (isChartConormalEnd_iff i I M r a).mpr ?_⟩
  exact ⟨rP, k, m.hom, c, e, hrP, hk, hm, hr, he, rfl⟩

end HodgeAtoms.Stack
