module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Thom.Connectivity
import Mathlib.LinearAlgebra.FreeModule.PID
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

section StabilityHelpers

universe w



/-- The coordinates of `padNonzero`: the first `n + 1` are those of `v`, the rest are zero. -/
theorem padNonzero_apply {n m : ℕ} (hnm : n ≤ m) (v : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ))
    (i : Fin (m + 1)) :
    (padNonzero hnm v).1 i = if h : i.val < n + 1 then v.1 ⟨i.val, h⟩ else 0 := by
  have hext : (padNonzero hnm v).1 i =
      Function.extend (Fin.castLE (Nat.add_le_add_right hnm 1)) v.1 0 i := by
    simp [padNonzero]
  rw [hext]
  split_ifs with h
  · exact (Fin.castLE_injective (Nat.add_le_add_right hnm 1)).extend_apply v.1 0
      (⟨i.val, h⟩ : Fin (n + 1))
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    exact h j.isLt




















end StabilityHelpers


end HodgeAtoms
