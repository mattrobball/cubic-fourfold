module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.ringedToposSinglePullbackComparisonFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.ringedToposModulePullbackFiniteLocalGenerators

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
variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
  (F : StackInGroupoids.Hom X (schemeStack Y))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
variable [∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
  HasWeakSheafify ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{u + 1}]
variable [∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
  ((etaleTopology X.toSchPseudofunctor).over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

local notation "φ" => inducedEtaleRingedToposMorphism
  (StMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY
local notation "Ω" =>
  Sigma.fst (sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap φ))

include hpSmooth in
/-- Pullback of the finite locally free étale differential module computes derived
pullback in degree zero and remains finite locally free. -/
@[blueprint "smooth_etale_cotangent_comparison.pullback_comparison_finite_locally_free"]
theorem smoothEtaleCotangentComparisonPullback :
      let g := inducedEtaleRingedToposMorphism F hY hX
      let M := (Sheaf.modulePullback _ _ g).obj Ω
      IsIso (ringedToposSinglePullbackComparison g 0 Ω) ∧
        ∃ q : M.LocalGeneratorsData.{u + 1},
          q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I := by
  obtain ⟨q, hq, hqFinite⟩ :=
    smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree p hY hB
  let g := inducedEtaleRingedToposMorphism F hY hX
  let M := (Sheaf.modulePullback _ _ g).obj Ω
  have hComparison : IsIso (ringedToposSinglePullbackComparison g 0 Ω) :=
    ringedToposSinglePullbackComparisonIsIsoOfFiniteLocallyFree
      p hY hB hX F q hq hqFinite
  have hGenerators : ∃ q' : M.LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∀ i, Finite (q'.generators i).I :=
    ringedToposModulePullbackPreservesFiniteLocalGenerators
      p hY hB hX F q hq hqFinite
  exact ⟨hComparison, hGenerators⟩

end HodgeAtoms.Stack
