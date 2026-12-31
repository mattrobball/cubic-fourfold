module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.api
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
/-- The conormal end of a closed immersion with its normalized chart model. -/
theorem exists_chartConormalEnd_of_isClosedImmersion {U P : Scheme.{u}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i]
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (c : comparisonIdeal i ≅ M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    let S := DerivedCategory.singleFunctor D 0
    ∃ (r : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
      (θ : (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅ M)
      (a : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
        (S.obj M)⟦(1 : ℤ)⟧),
      isChartEtaleModuleComparison U _ M r θ.hom ∧ isChartConormalEnd i I M r a := by
  intro hP hU D τ S
  obtain ⟨k, hk⟩ := exists_chartCotangentKernelComparison_of_isClosedImmersion i
  have hs := HodgeAtoms.isLocallySurjective_structureMap_of_isClosedImmersion hP hU
    (schemeStackMap_isClosedImmersion i)
  obtain ⟨e, he⟩ := cotangentConormalTruncation_of_surj
    (inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU).structureMap hs
  exact exists_chartConormalEnd_of_kernel i I M c k hk e he

end HodgeAtoms.Stack
