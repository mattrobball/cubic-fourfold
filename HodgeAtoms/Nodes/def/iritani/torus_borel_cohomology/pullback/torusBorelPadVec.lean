module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Padding families of nonzero complex vectors by zero. -/
@[blueprint "torus_borel_pad_vec"]
def torusBorelPadVec (ι : Type) {n m : ℕ} (h : n ≤ m) :
    C(TorusVectors ι n, TorusVectors ι m) :=
  ⟨fun v i => padNonzero h (v i), continuous_pi fun i =>
    ((Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right h 1))).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _⟩

/-- Padding commutes with the coordinatewise torus action. -/
@[blueprint "torus_borel_pad_vec_smul"]
theorem torusBorelPadVec_smul (ι : Type) {n m : ℕ} (h : n ≤ m) (t : ι → ℂˣ)
    (v : TorusVectors ι n) :
    torusBorelPadVec ι h (t • v) = t • torusBorelPadVec ι h v := by
  funext i
  apply Subtype.ext
  funext j
  change (padNonzero h ((t • v) i)).1 j = (t i : ℂ) * (padNonzero h (v i)).1 j
  rw [padNonzero_apply, padNonzero_apply]
  by_cases hj : j.val < n + 1
  · rw [dite_eq_left hj, dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]

end HodgeAtoms
