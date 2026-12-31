module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api

public section

namespace HodgeAtoms

/-- Negating the cocharacter reverses the shear of the two torus coordinates. -/
theorem seidelTorusShear_neg_apply (k : ℤ) (t : Bool → ℂˣ) :
    seidelTorusShear k (seidelTorusShear (-k) t) = t := by
  funext i
  cases i
  · rfl
  · change seidelFibreCharacter k (seidelTorusShear (-k) t) = t true
    rw [seidelFibreCharacter_apply]
    change seidelFibreCharacter (-k) t * t false ^ (-k) = t true
    rw [seidelFibreCharacter_apply, neg_neg, zpow_neg, mul_inv_cancel_right]

/-- The first coordinate of the shear is the fibre character. -/
theorem seidelTorusShear_apply_true (k : ℤ) (t : Bool → ℂˣ) :
    seidelTorusShear k t true = seidelFibreCharacter k t :=
  rfl

/-- The second coordinate of the shear is the second coordinate. -/
theorem seidelTorusShear_apply_false (k : ℤ) (t : Bool → ℂˣ) :
    seidelTorusShear k t false = t false :=
  rfl

end HodgeAtoms
