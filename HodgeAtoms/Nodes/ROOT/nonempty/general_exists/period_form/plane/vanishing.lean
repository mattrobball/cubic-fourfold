module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.determinants
import Mathlib.Tactic.FinCases

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
local notation "emb(" y ")" => (![y 0, -y 0, y 1, -y 1, y 2, -y 2] : Fin 6 → ℂ)

/-- The period lift of a homogeneous polynomial in six variables, at a point of the space of the
vectors `(y₀, -y₀, y₁, -y₁, y₂, -y₂)` where the gradient is not zero, is zero on four vectors of
this space. -/
@[blueprint "nl_period_plane_vanishing"]
theorem periodLift_plane_eq_zero {d : ℕ} {F : MvPolynomial (Fin 6) ℂ} (hF : F.IsHomogeneous (d + 1))
    (y : Fin 3 → ℂ) (hx : ∃ i, eval emb(y) (pderiv i F) ≠ 0) (z : Fin 4 → Fin 3 → ℂ) :
    periodLift (n := 4) F emb(y) (fun j => emb((z j))) = 0 := by
  refine (periodLift_apply (k := 3) hF _ hx _).trans ?_
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun j _ => ?_)).trans (zero_add _)
  · refine complexDetForm_eq_zero_of_four (s := ![2, 3, 4, 5]) (by decide) (q := z) fun i => ?_
    fin_cases i <;> rfl
  · refine mul_eq_zero_of_right _ ?_
    refine complexDetForm_eq_zero_of_four (s := ![2, 3, 4, 5]) (by decide)
      (q := vecCons y (j.removeNth z)) fun i => ?_
    fin_cases i <;> rfl

end HodgeAtoms
