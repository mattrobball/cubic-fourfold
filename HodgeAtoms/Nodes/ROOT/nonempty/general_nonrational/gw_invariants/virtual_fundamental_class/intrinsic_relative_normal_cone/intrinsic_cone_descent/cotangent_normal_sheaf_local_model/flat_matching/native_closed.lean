module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_end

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
/-- Identify the truncated cotangent complex with the native conormal module in degree
minus one, retaining the normalized comparison with the Zariski ideal. -/
theorem chartClosedConormalIso {U P : Scheme.{u}} (i : U ⟶ P)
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
      (θ : (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅ M)
      (a : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
        (S.obj M)⟦(1 : ℤ)⟧),
      isChartEtaleModuleComparison U _ M r θ.hom ∧ isChartConormalEnd i I M r a := by
  intro M hP hU D τ S
  obtain ⟨_, θ, _, _, _⟩ := exists_chartConormalEnd_of_isClosedImmersion i I
    (comparisonIdeal i) (Iso.refl _)
  let c : comparisonIdeal i ≅ M :=
    θ.symm ≪≫ (normalChartEtaleModule U).mapIso i.conormalObjIsoPullbackKer.symm
  exact exists_chartConormalEnd_of_isClosedImmersion i I M c

end HodgeAtoms.Stack
