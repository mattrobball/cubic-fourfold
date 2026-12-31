module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme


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
theorem chartClosedConormal_normalized {U P : Scheme.{u}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i]
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i)) :
    let M := (normalChartEtaleModule U).obj i.conormal.obj
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    let S := DerivedCategory.singleFunctor D 0
    ∃ (r : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
      (a : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
        (S.obj M)⟦(1 : ℤ)⟧),
      isChartEtaleModuleComparison U _ M r ((normalChartEtaleModule U).map i.conormalObjIsoPullbackKer.inv) ∧ isChartConormalEnd i I M r a := by
  intro M hP hU D τ S
  obtain ⟨k, hk⟩ := exists_chartCotangentKernelComparison_of_isClosedImmersion i
  have hs := HodgeAtoms.isLocallySurjective_structureMap_of_isClosedImmersion hP hU
    (schemeStackMap_isClosedImmersion i)
  obtain ⟨e, he⟩ := cotangentConormalTruncation_of_surj
    (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU).structureMap hs
  obtain ⟨rP, hrP⟩ := exists_chartEtaleModel P i.ker.sheaf inferInstance _ (Iso.refl _)
  obtain ⟨m, hm⟩ := exists_chartConormalModuleIso i k
  set θt := (normalChartEtaleModule U).mapIso i.conormalObjIsoPullbackKer.symm with hθt
  set p := (normalChartEtaleModulePullbackComparison i).app i.ker.sheaf ≪≫ m with hp
  set c : comparisonIdeal i ≅ M := p.symm ≪≫ θt with hc
  obtain ⟨r, hθ⟩ := exists_chartEtaleModel U ((Scheme.Modules.pullback i).obj i.ker.sheaf)
    inferInstance M θt
  have heq2 : (normalChartEtaleModule U).map i.conormalObjIsoPullbackKer.inv = θt.hom := by
    simp only [hθt, Functor.mapIso_hom, Iso.symm_hom]
  have hr : isChartModulePullbackMap i i.ker.sheaf _ M rP r (m.hom ≫ c.hom) := by
    apply chartPullbackComparison_sections i i.ker.sheaf _ M rP (Iso.refl _) hrP
      (m.hom ≫ c.hom) r
    convert hθ using 2
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
    exact (congrArg
      (fun g => (normalChartEtaleModulePullbackComparison i).hom.app i.ker.sheaf ≫ g)
      (Category.id_comp _)).trans
      ((Category.assoc _ _ _).symm.trans (Iso.hom_inv_id_assoc p θt.hom))
  let a := (τ.truncGE (-1)).mapIso (@schemeCotangentPresentationIso U P i I loc).symm ≪≫
    e ≪≫ (shiftFunctor (DerivedCategory D) (1 : ℤ)).mapIso (S.mapIso c)
  refine ⟨r, a, heq2 ▸ hθ, (isChartConormalEnd_iff i I M r a).mpr ?_⟩
  exact ⟨rP, k, m.hom, c, e, hrP, hk, hm, hr, he, rfl⟩

end HodgeAtoms.Stack
