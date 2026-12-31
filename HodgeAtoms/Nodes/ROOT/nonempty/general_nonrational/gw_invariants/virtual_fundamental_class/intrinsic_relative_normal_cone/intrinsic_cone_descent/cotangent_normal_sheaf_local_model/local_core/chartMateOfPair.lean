module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartMateOpenPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOpenTestValue

public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "OpenAt" S:arg W:arg =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj W
/-- Equality of a model section and the adjunction mate follows from evaluation on section pairs. -/
theorem chartMateSection_of_pair {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (Φ : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MU ⟶ MV)
    (W : U.Opens)
    (x : (schemeEtaleZariskiModulePresheaf U MU).obj (op W))
    (y : (schemeEtaleZariskiModulePresheaf V MV).obj (op (h ⁻¹ᵁ W)))
    (hxy : ∀ q : (sectionPairPresheaf (schemeStackMap h) (OpenAt U W) (SDM U) (SDM V)).obj
        (op (OpenAt V (h ⁻¹ᵁ W))),
      Φ.val.app (op (OpenAt V (h ⁻¹ᵁ W)))
        (etaleSectionPullbackPub (schemeStackMap h) (SDM U) (SDM V) MU (OpenAt U W)
          (OpenAt V (h ⁻¹ᵁ W)) q x) = y) :
    y = chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ)
        W x := by
  have he := chartMateSection_openPair h MU MV Φ W x
  dsimp only at he
  rw [cast_eq, cast_eq] at he
  exact ((he.trans (hxy _))).symm

end HodgeAtoms.Stack.CotangentLocal
