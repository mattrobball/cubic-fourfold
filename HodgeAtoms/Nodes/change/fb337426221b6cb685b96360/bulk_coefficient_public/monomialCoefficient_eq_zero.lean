module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.bulkLevel
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.monomialCoefficient
public import Mathlib.LinearAlgebra.DirectSum.Basis

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop



variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : {a : ℕ // 0 < a} → ℕ)




/-- The coefficient of an ordered monomial vanishes on the steps of the bulk filtration of
`(⨁ V_j) ⊗ ℂ[b]` from its level on. -/
theorem monomialCoefficient_eq_zero (μ : BulkIndex d) (n : ℕ) (hn : bulkLevel μ ≤ n)
    (y : (⨁ j, V j) ⊗[ℂ] ConeBulkSuperPoly ℂ d) (hy : y ∈ coefficientFiltration V d n) :
    monomialCoefficient d (⨁ j, V j) μ y = 0 := by
  have hle : coefficientFiltration V d n ≤
      LinearMap.ker (monomialCoefficient d (⨁ j, V j) μ) := by
    refine Submodule.map₂_le.2 fun e _ s hs => ?_
    rw [LinearMap.mem_ker]
    change (TensorProduct.rid ℂ (⨁ j, V j)) (e ⊗ₜ[ℂ] (bulkBasis d).coord μ s) = 0
    rw [bulkBasis_coord_eq_zero d μ n hn s hs, TensorProduct.tmul_zero, map_zero]
  exact LinearMap.mem_ker.1 (hle hy)





end HodgeAtoms.FormalLoop
