module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Successive singular cup powers are formed by cupping the preceding power with the class. -/
theorem singularCohomologyCupPower_succ (X : TopCat.{u}) {K : Type u} [Field K]
    (P : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) (a : ℕ) :
    (singularCohomologyCupPower X P).1 (a + 1) =
      X.singularCup K (λ_ _).inv (λ_ _).hom (2 * a) 2 (2 * (a + 1)) (by ring)
        ((singularCohomologyCupPower X P).1 a) P := by
  exact (singularCohomologyCupPower X P).2.2.1 a

end HodgeAtoms
