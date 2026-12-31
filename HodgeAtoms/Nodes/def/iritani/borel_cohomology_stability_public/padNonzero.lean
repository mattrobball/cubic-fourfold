module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Thom.Connectivity
import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Topology.Algebra.Module.ExtendByZero

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

section StabilityHelpers

universe w


/-- Zero-padding of a nonzero vector of `K^(n+1)` to a nonzero vector of `K^(m+1)`, for `n ≤ m`:
the extension by zero along `Fin.castLE` that defines `finiteModelInclusion`. -/
def padNonzero {K : Type*} [NormedField K] {n m : ℕ} (hnm : n ≤ m)
    (v : Units.nonZeroSubMul K (Fin (n + 1) → K)) :
    Units.nonZeroSubMul K (Fin (m + 1) → K) :=
  ⟨Function.ExtendByZero.continuousLinearMap K K
      (Fin.castLE (Nat.add_le_add_right hnm 1)) v.val,
    (map_ne_zero_iff _ (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
      K K _ (Fin.castLE_injective _)).injective).2 v.property⟩





















end StabilityHelpers


end HodgeAtoms
