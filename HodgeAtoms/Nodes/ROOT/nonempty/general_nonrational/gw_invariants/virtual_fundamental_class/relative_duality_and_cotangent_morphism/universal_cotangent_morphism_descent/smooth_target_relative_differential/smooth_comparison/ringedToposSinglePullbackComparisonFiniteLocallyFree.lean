module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

variable {Y B : Scheme.{u}} (p : Y ⟶ B) [hpSmooth : Smooth p]
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [∀ (V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
  HasWeakSheafify ((etaleTopology (schemeStack Y).toSchPseudofunctor).over V) AddCommGrpCat.{u + 1}]
variable [∀ (V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
  ((etaleTopology (schemeStack Y).toSchPseudofunctor).over V).WEqualsLocallyBijective
    AddCommGrpCat.{u + 1}]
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

/-- A single-degree derived pullback comparison is an isomorphism when the module has finite
locally free local generators. -/
@[blueprint "ringed_topos_single_pullback_comparison_finite_locally_free"]
theorem ringedToposSinglePullbackComparisonIsIsoOfFiniteLocallyFree
    (q : SheafOfModules.LocalGeneratorsData.{u + 1} Ω)
    (hq : q.IsLocallyFreeData)
    (hfin : ∀ i, Finite (q.generators i).I) :
    IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F hY hX) 0 Ω) := by
  haveI hft : q.IsFiniteType := ⟨fun i ↦ ⟨hfin i⟩⟩
  haveI := hq
  have hfp : SheafOfModules.IsFinitePresentation Ω := q.isFinitePresentation
  have hlf : SheafOfModules.IsLocallyFree Ω := q.isLocallyFree
  have hFLF : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (EtaleRing (schemeStack Y))) Ω :=
    ⟨hlf, hfp⟩
  exact singlePullbackIsIsoOfFiniteLocallyFree _ _ _ _ hFLF

end HodgeAtoms.Stack
