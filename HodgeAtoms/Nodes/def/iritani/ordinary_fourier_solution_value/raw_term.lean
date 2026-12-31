module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort

public noncomputable section

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- The guarded raw summand of `OrdinaryFourierSolutionValue` at target indices `(l, m, z)` and
summation tuple `t = (d, k, a, vIndex, factors)`. -/
@[blueprint "ordinary_fourier_solution_raw_term"]
def ordinaryFourierSolutionRawTerm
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
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) : H :=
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
      genusZeroFundamentalSolution B b odd cor (b a) (odd a) d powers ((k : ℤ) - z).toNat

end HodgeAtoms
