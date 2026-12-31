module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- The fourth cup power of a degree-two class is the cup square of its cup square. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.fourth_cup_power"]
theorem singularCohomologyCupPower_four (X : TopCat.{u}) {K : Type u} [Field K]
    (P : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :
    (singularCohomologyCupPower X P).1 4 =
      X.singularCup K (λ_ _).inv (λ_ _).hom 4 4 8 rfl
        (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P)
        (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P) := by
  let H : ℕ → Type u := fun n => X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n
  have hmul := (singularCohomologyCupAlgebra X K).1
  have hsq : DirectSum.of H 4 (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P) =
      DirectSum.of H 2 P * DirectSum.of H 2 P := (hmul 2 2 P P).symm
  have hfour : DirectSum.of H 8 (X.singularCup K (λ_ _).inv (λ_ _).hom 4 4 8 rfl
      (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P)
      (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P)) =
      DirectSum.of H 4 (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P) *
        DirectSum.of H 4 (X.singularCup K (λ_ _).inv (λ_ _).hom 2 2 4 rfl P P) :=
    (hmul 4 4 _ _).symm
  have hpow : DirectSum.of H 8 ((singularCohomologyCupPower X P).1 4) =
      DirectSum.of H 2 P ^ 4 := (singularCohomologyCupPower X P).2.2.2.1 4
  apply DirectSum.of_injective (β := H) 8
  rw [hpow, hfour, hsq]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

end HodgeAtoms
