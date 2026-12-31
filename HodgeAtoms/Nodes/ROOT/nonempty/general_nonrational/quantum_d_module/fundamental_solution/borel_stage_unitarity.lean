module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- Pulling a scalar out of the first input of the genus-zero fundamental solution.
The coefficient at z-power `0` is the input itself, so it scales linearly. At z-power
`k + 1`, the correlator's linearity in the last (non-psi) insertion and
`descendantBulkCoefficient_map` pull the scalar out of the descendant bulk coefficient,
`pairing.symm` is linear, and the two scalar actions commute. -/
theorem gfs_smul_input
    {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H)
    (odd : I → Bool) (correlator : D → ℕ → List H → Module.Dual A H)
    (hsmul : ∀ d k (p : A) (x : H) (xs : List H),
      correlator d k ((p • x) :: xs) = p • correlator d k (x :: xs))
    (p : A) (a : H) (aOdd : Bool) (d : D) (m : I →₀ ℕ) (j : ℕ) :
    HodgeAtoms.genusZeroFundamentalSolution pairing insertion odd correlator (p • a) aOdd d m j =
      p • HodgeAtoms.genusZeroFundamentalSolution pairing insertion odd correlator a aOdd d m j := by
  classical
  cases j with
  | zero =>
    rw [HodgeAtoms.genusZeroFundamentalSolution_zero,
      HodgeAtoms.genusZeroFundamentalSolution_zero]
    by_cases hdm : d = 0 ∧ m = 0 <;> simp [hdm]
  | succ k =>
    rw [HodgeAtoms.genusZeroFundamentalSolution_succ,
      HodgeAtoms.genusZeroFundamentalSolution_succ]
    by_cases hdm : d = 0 ∧ m = 0
    · simp [hdm]
    · rw [ite_eq_right hdm, ite_eq_right hdm]
      set s := (if aOdd then m.toMultiset.toList.countP odd else 0) with hs
      have hdbc : HodgeAtoms.descendantBulkCoefficient odd m
            (fun (word : List I) => correlator d k ((p • a) :: word.map insertion)) =
          p • HodgeAtoms.descendantBulkCoefficient odd m
            (fun (word : List I) => correlator d k (a :: word.map insertion)) := by
        have h1 : (fun (word : List I) => correlator d k ((p • a) :: word.map insertion)) =
            (fun (word : List I) => p • correlator d k (a :: word.map insertion)) := by
          funext (word : List I)
          exact hsmul d k p a (word.map insertion)
        rw [h1]
        have h2 := HodgeAtoms.descendantBulkCoefficient_map
          ((LinearMap.lsmul A (Module.Dual A H) p).restrictScalars ℚ) odd m
          (fun (word : List I) => correlator d k (a :: word.map insertion))
        have h3 : ∀ word : List I,
            (LinearMap.lsmul A (Module.Dual A H) p).restrictScalars ℚ
              (correlator d k (a :: word.map insertion)) =
            p • correlator d k (a :: word.map insertion) := fun _ => rfl
        rw [show (fun (word : List I) => p • correlator d k (a :: word.map insertion)) =
            (fun (word : List I) => (LinearMap.lsmul A (Module.Dual A H) p).restrictScalars ℚ
              (correlator d k (a :: word.map insertion))) from (funext h3).symm]
        exact h2.symm
      rw [hdbc]
      rw [map_smul]
      rw [smul_comm]

