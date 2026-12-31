module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.smooth_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski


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
variable [∀ (V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
  HasWeakSheafify ((etaleTopology (schemeStack Y).toSchPseudofunctor).over V) AddCommGrpCat.{u + 1}]
variable [∀ (V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
  ((etaleTopology (schemeStack Y).toSchPseudofunctor).over V).WEqualsLocallyBijective
    AddCommGrpCat.{u + 1}]

local notation "φ" => inducedEtaleRingedToposMorphism
  (StMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY
local notation "Ω" =>
  Sigma.fst (sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap φ))

include hpSmooth in
/-- The relative differential module on the small étale site is finite locally free
for a smooth morphism of schemes. -/
@[blueprint "smooth_etale_cotangent_comparison.differentials_finite_locally_free"]
theorem smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree :
    ∃ q : SheafOfModules.LocalGeneratorsData.{u + 1} Ω,
      q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I :=
  EtaleDiffLF.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFreeOfZariski
    p hY hB (schemeDifferentialPair_isFiniteLocallyFree p)

end HodgeAtoms.Stack
