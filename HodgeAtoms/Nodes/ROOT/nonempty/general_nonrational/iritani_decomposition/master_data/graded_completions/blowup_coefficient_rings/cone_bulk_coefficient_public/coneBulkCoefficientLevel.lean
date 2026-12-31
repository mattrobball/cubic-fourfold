module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Data.DFinsupp.Small
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms


end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The level of the cone-bulk filtration at which the coefficient at the curve class `c` and the
bulk monomial `mb` is read: the larger of `⌊max 0 (wt c)⌋` and one more than every index and
exponent occurring in `mb`. -/
noncomputable def coneBulkCoefficientLevel {M : Type} [AddCommMonoid M] (wt : M →+ ℝ) {d : {a : ℕ // 0 < a} → ℕ}
    (c : M) (mb : BulkIndex[d]) : ℕ :=
  max (Nat.floor (max 0 (wt c)))
    (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)



end HodgeAtoms.BlowupCoefficientRings
