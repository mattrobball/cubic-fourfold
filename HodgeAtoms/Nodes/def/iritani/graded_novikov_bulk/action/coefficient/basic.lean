module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Antidiagonal
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

namespace HodgeAtoms

variable (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
  (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The sign of sorting the product of two odd bulk monomials, both written in increasing order. -/
def oddMonomialSign (s t : Finset OddIdx[d]) : ℤ :=
  (-1) ^ TauCeti.koszulExponent (fun _ : OddIdx[d] => (1 : ZMod 2))
    (Finsupp.indicator s fun _ _ => 1) (Finsupp.indicator t fun _ _ => 1)

end HodgeAtoms
