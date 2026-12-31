module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort

public noncomputable section

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Unfolding equation for `ordinaryFourierSolutionRawTerm`. -/
theorem ordinaryFourierSolutionRawTerm_def
    {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [LinearOrder I] [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : D → L)
    (character : D → A)
    (b : Module.Basis I A H)
    (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ : L → (J →₀ ℕ) → H)
    (v : L → (J →₀ ℕ) → Polynomial H)
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z t =
      let d := t.1
      let k := t.2.1
      let a := t.2.2.1
      let vIndex := t.2.2.2.1
      let factors := t.2.2.2.2
      let labels := factors.map Prod.fst
      let positions := factors.map Prod.snd
      let blocks := vIndex :: positions
      if exponent d + (blocks.map Prod.fst).sum ≠ l ∨ (blocks.map Prod.snd).sum ≠ m ∨
          (k : ℤ) < z ∨ ¬ labels.Pairwise (· ≤ ·) ∨
          (∃ j, Odd (bulkDegree j) ∧ 1 < m j) then 0
      else
        let word := blocks.flatMap fun x => x.2.toMultiset.sort
        let sign : A := bulkKoszulSign bulkDegree word.get
        let coeff := ((b.repr ((v vIndex.1 vIndex.2).coeff k)) a) *
          (factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod
        let powers := (labels : Multiset I).toFinsupp
        let odd (j : I) := decide (deg j % 2 = 1)
        (sign * character d * coeff) •
          genusZeroFundamentalSolution B b odd cor (b a) (odd a) d powers ((k : ℤ) - z).toNat := by
  rfl

end HodgeAtoms
