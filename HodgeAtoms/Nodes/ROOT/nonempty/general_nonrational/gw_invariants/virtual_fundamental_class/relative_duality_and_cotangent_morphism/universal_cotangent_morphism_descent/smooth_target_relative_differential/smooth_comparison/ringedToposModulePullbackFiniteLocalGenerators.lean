module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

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
variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
  (F : StackInGroupoids.Hom X (schemeStack Y))
variable [∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
  HasWeakSheafify ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{u + 1}]
variable [∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
  ((etaleTopology X.toSchPseudofunctor).over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

local notation "φ" => inducedEtaleRingedToposMorphism
  (StMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY
local notation "Ω" =>
  Sigma.fst (sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap φ))

/-- Pullback along a morphism of ringed topoi carries finite locally free local generator data
to finite locally free local generator data. -/
@[blueprint "ringed_topos_module_pullback_finite_local_generators"]
theorem ringedToposModulePullbackPreservesFiniteLocalGenerators
    (q : SheafOfModules.LocalGeneratorsData.{u + 1} Ω)
    (hq : q.IsLocallyFreeData)
    (hfin : ∀ i, Finite (q.generators i).I) :
    ∃ q' : SheafOfModules.LocalGeneratorsData.{u + 1}
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω),
      q'.IsLocallyFreeData ∧ ∀ i, Finite (q'.generators i).I := by
  letI := instHasSheafifyType (etaleTopology (schemeStack Y).toSchPseudofunctor)
  letI := instHasSheafifyType (etaleTopology X.toSchPseudofunctor)
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    etaleSite_hasPullbacks (schemeStack Y).toSchPseudofunctor
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  exact modulePullbackPreservesFiniteLocalGenerators.{u + 1} _ _ _ q hq hfin

end HodgeAtoms.Stack
