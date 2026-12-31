module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Every curve derivation kills the unit of the coefficient algebra. -/
theorem curveDerivation_one
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (χ : C →+ ℂ) (w : ℂ) :
    ops.curveDerivation χ w (1 : T) = 0 := by
  have h := ops.curveDerivation_mul χ w 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h2 : ops.curveDerivation χ w 1 + 0 =
      ops.curveDerivation χ w 1 + ops.curveDerivation χ w 1 := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- Every curve derivation kills complex scalars embedded in the coefficient algebra. -/
theorem curveDerivation_algebraMap
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (χ : C →+ ℂ) (w : ℂ) (c : ℂ) :
    ops.curveDerivation χ w (algebraMap ℂ T c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, curveDerivation_one, smul_zero]

/-- A curve derivation of a scalar coordinate of a tensor commutes with applying the
coordinate to a cohomology-first tensor: both sides equal the coordinate scalar times the
derivation of the coefficient. -/
theorem curveDerivation_lid_rTensor_coord
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {iota H : Type} [AddCommGroup H] [Module ℂ H]
    (basis : Module.Basis iota ℂ H) (i : iota) (χ : C →+ ℂ) (v : H ⊗[ℂ] T) :
    ops.curveDerivation χ 0
        (TensorProduct.lid ℂ T (LinearMap.rTensor T (basis.coord i) v)) =
      TensorProduct.lid ℂ T (LinearMap.rTensor T (basis.coord i)
        (LinearMap.lTensor H (ops.curveDerivation χ 0) v)) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u t =>
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, TensorProduct.lid_tmul, Algebra.smul_def, Algebra.smul_def,
        ops.curveDerivation_mul, curveDerivation_algebraMap, zero_mul, zero_add]

end HodgeAtoms
