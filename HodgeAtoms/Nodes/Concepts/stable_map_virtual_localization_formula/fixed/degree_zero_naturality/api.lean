module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

/-!
# Naturality of the degree-zero comparison of pullbacks
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- The comparison from the derived pullback of a module in degree zero to its pullback in degree
zero is natural in the module. -/
theorem dmDegreeZeroPullback_naturality {X F : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {M N : DifferentialStackModules X} (μ : M ⟶ N) :
    (dmStackDerivedPullback i hX hF).map ((DerivedCategory.singleFunctor _ 0).map μ) ≫
        dmDegreeZeroPullback i hX hF N =
      dmDegreeZeroPullback i hX hF M ≫
        (DerivedCategory.singleFunctor _ 0).map ((dmModulePullback i hX hF).map μ) := by
  exact ringedToposSinglePullbackComparison_naturality (inducedEtaleRingedToposMorphism i hX hF) 0 μ

end HodgeAtoms
