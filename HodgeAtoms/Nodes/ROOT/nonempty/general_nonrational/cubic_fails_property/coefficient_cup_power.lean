module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup

@[expose] public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Let `T` be a topological space and `P ∈ H²(T; ℚ)`. Let `c` be the map `Hⁿ(T; ℚ) → Hⁿ(T; ℂ)`
induced by the inclusion `ℚ → ℂ` of coefficients. Then `c` sends each cup power `Pᵃ` to the cup
power `(c P)ᵃ`; for `a = 0` this says that `c` sends the unit class to the unit class. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power"]
theorem coefficient_cup_power (T : TopCat.{0})
    (P : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :
    let c : ∀ n, T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n := fun n =>
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℂ T).1).hom).hom
    ∀ a : ℕ, c (2 * a) ((singularCohomologyCupPower T P).1 a) =
      (singularCohomologyCupPower T (c 2 P)).1 a := by
  intro c a
  obtain ⟨-, h1, hcup, -⟩ := complexCoefficientCupMultiplicative T
  induction a with
  | zero =>
    exact (congrArg (c (2 * 0)) (singularCohomologyCupPower T P).2.1).trans
      (h1.trans (singularCohomologyCupPower T (c 2 P)).2.1.symm)
  | succ a ih =>
    refine (congrArg (c (2 * (a + 1))) ((singularCohomologyCupPower T P).2.2.1 a)).trans ?_
    refine Eq.trans (hcup (2 * a) 2 _ P) ?_
    refine Eq.trans ?_ ((singularCohomologyCupPower T (c 2 P)).2.2.1 a).symm
    exact congrArg (fun w => T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom (2 * a) 2 (2 * a + 2) rfl w (c 2 P)) ih

end HodgeAtoms
