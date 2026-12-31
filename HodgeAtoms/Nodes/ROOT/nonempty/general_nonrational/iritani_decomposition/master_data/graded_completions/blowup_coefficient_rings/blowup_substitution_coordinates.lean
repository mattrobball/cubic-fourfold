module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace HodgeAtoms.BlowupCoefficientRings

local notation "Lattice[" A "]" => (A × (Fin 3 → ℤ))

/-- Lattice substitution for `S = y a^s`: add the S-exponent to the y-exponent,
then multiply the original S-exponent by s to get the exponent of a. -/
@[blueprint "blowup_substitution_coordinates"]
def blowupSubstitutionCoordinates (A : Type) [AddCommGroup A] (s : ℕ) :
    (Lattice[A] →+ Lattice[A]) × (Lattice[A] →+ ℤ) :=
  ⟨{ toFun := fun v => (v.1, ![v.2 0, v.2 1 + v.2 2, 0])
     map_zero' := Prod.ext rfl (by funext i; fin_cases i <;> rfl)
     map_add' := fun u v => Prod.ext rfl (by
       funext i
       fin_cases i
       · rfl
       · change (u.2 1 + v.2 1) + (u.2 2 + v.2 2) =
           (u.2 1 + u.2 2) + (v.2 1 + v.2 2)
         abel
       · rfl) },
   { toFun := fun v => (s : ℤ) * v.2 2
     map_zero' := by simp
     map_add' := fun u v => by simp [mul_add] }⟩

end HodgeAtoms.BlowupCoefficientRings
