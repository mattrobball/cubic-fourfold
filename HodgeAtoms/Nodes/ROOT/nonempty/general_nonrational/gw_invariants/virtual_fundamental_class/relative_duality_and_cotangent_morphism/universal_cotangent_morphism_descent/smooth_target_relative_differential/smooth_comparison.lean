module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonAugmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonPullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

variable {Y B : Scheme.{u}} (p : Y ⟶ B) [hpSmooth : Smooth p]
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (StMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY
local notation "Ω" =>
  Sigma.fst (sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap φ))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
include hpSmooth in
/-- Smoothness makes the canonical cotangent augmentation invertible. The étale
differential sheaf and each ordinary pullback have finite locally free generators,
and their degree-zero ordinary pullback computes derived pullback. -/
@[blueprint "smooth_etale_cotangent_comparison"]
theorem smoothEtaleCotangentComparison :
    IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Sheaf.RingedToposMorphism.structureMap φ)).choose) ∧
    (∃ q : SheafOfModules.LocalGeneratorsData.{u + 1} Ω, q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I) ∧
    ∀ {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
      (F : StackInGroupoids.Hom X (schemeStack Y))
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))],
      let g := inducedEtaleRingedToposMorphism F hY hX
      let M := (Sheaf.modulePullback _ _ g).obj Ω
      IsIso (ringedToposSinglePullbackComparison g 0 Ω) ∧
        ∃ q : M.LocalGeneratorsData.{u + 1}, q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I := by
  constructor
  · exact smoothEtaleCotangentComparisonAugmentation p hY hB
  constructor
  · exact smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree p hY hB
  · intro X hX F instX
    exact smoothEtaleCotangentComparisonPullback p hY hB hX F

end HodgeAtoms.Stack
