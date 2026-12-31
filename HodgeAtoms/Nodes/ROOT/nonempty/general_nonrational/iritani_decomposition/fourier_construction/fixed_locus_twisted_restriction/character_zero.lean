module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import Mathlib.Data.Finsupp.Defs
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The trivial character of a split torus acts by the identity on every
complex. -/
theorem bigJFixed_character_zero {S : Scheme.{0}} {r : ℕ} {R : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{0} (Fin r))).X.left))
    (M : DerivedCategory (DifferentialStackModules R)) :
    derivedUnitAction (dmMonomialEndo f (0 : Fin r →₀ ℤ)) M = 𝟙 M := by
  have h : dmMonomialEndo f (0 : Fin r → ℤ) = 𝟙 _ :=
    dmMonomialEndo_eq_one_of_pullback f 0 fun U j => by
      rw [splitTorusMonomial_zero_eq_one]
      exact map_one _
  rw [Finsupp.coe_zero, h]
  exact derivedUnitAction_id M

end HodgeAtoms.Stack
