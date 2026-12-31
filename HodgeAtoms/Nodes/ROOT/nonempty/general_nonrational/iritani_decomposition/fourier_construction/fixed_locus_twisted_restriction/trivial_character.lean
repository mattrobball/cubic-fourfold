module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

/-- The trivial character of the split torus of rank one acts as the identity on every object of
the derived category of a stack mapping to the torus. -/
theorem bigJFixed_trivial_character_action {S : Scheme.{0}} {Q : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (T : DerivedCategory (DifferentialStackModules Q)) :
    derivedUnitAction (Z := Q)
      (dmMonomialEndo g (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) T = 𝟙 T := by
  have hz : dmMonomialEndo g (0 : Fin 1 → ℤ) = 𝟙 _ := by
    apply dmMonomialEndo_eq_one_of_pullback g 0
    intro U j
    rw [splitTorusMonomial_zero_eq_one, map_one]
  exact (congrArg (fun σ => derivedUnitAction (Z := Q) σ T) hz).trans (derivedUnitAction_id T)

end HodgeAtoms.Stack
