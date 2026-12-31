module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic

public noncomputable section

namespace HodgeAtoms

open scoped Classical in
/-- Multiplication of a chamber scalar and a cohomological positive loop,
collecting the numerical powers and sorting the odd variables on the left. -/
@[blueprint "fourier_chamber_scalar_action"]
def FourierChamberScalarAction {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ)
    (c : L → (J →₀ ℕ) → Polynomial ℂ) (v out : L → (J →₀ ℕ) → Polynomial H) : Prop :=
  ∀ l m, let term (t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
      if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
        bulkKoszulSign bulk word.get • ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
      else 0
    (Function.support term).Finite ∧ out l m = ∑ᶠ t, term t

end HodgeAtoms
