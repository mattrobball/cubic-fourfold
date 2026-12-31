module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

set_option maxRecDepth 2048 in
/-- The complexified Hodge-circle matrix is obtained from the real matrix entrywise. -/
@[blueprint "hodge_circle_complex_matrix"]
theorem hodgeCircleComplexMatrix
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H)
    (b : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H) (z : Circle) :
    let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
    let g := CircleAction.circle_action D z
    let c := e.symm.trans ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H) g).trans e)
    Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) ((Algebra.TensorProduct.basis ℝ b).toGL g) =
      (Algebra.TensorProduct.basis ℂ b).toGL c := by
  intro e g c
  let φ : ℝ →ₐ[ℚ] ℂ := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  let j := TensorProduct.map φ.toLinearMap (LinearMap.id (R := ℚ) (M := H))
  let lift : (ℝ ⊗[ℚ] H) →ₗ[ℚ] (ℂ ⊗[ℚ] H) :=
    e.toLinearMap.restrictScalars ℚ ∘ₗ
      (TensorProduct.mk ℝ ℂ (ℝ ⊗[ℚ] H) 1).restrictScalars ℚ
  have hLift : j = lift := by
    apply TensorProduct.ext'
    intro a x
    change j (a ⊗ₜ[ℚ] x) = e ((1 : ℂ) ⊗ₜ[ℝ] (a ⊗ₜ[ℚ] x))
    simp only [j, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      e, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
    change algebraMap ℝ ℂ a ⊗ₜ[ℚ] x = (a • (1 : ℂ)) ⊗ₜ[ℚ] x
    rw [Algebra.smul_def, mul_one]
  have hj (x : ℝ ⊗[ℚ] H) : j x = e ((1 : ℂ) ⊗ₜ[ℝ] x) :=
    DFunLike.congr_fun hLift x
  have hIntertwine (x : ℝ ⊗[ℚ] H) : j (g x) = c (j x) := by
    rw [hj, hj]
    simp only [c, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.baseChange_tmul]
  have hBasis (K : Type) [Field K] [Algebra ℚ K] :
      Algebra.TensorProduct.basis K b = b.baseChange K := by
    ext i
    simp [Module.Basis.baseChange_apply, Algebra.TensorProduct.basis_apply]
  apply Units.ext
  let d := Module.finrank ℚ H
  change ((Algebra.TensorProduct.basis ℝ b).toGL g : Matrix (Fin d) (Fin d) ℝ).map
      (algebraMap ℝ ℂ) = ((Algebra.TensorProduct.basis ℂ b).toGL c : Matrix (Fin d) (Fin d) ℂ)
  rw [hBasis ℝ, hBasis ℂ, Module.Basis.coe_toGL, Module.Basis.coe_toGL]
  have hφ : φ.toRingHom = algebraMap ℝ ℂ := rfl
  rw [← hφ]
  apply Matrix.ext
  intro i k
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hBasisMap : j (b.baseChange ℝ k) = b.baseChange ℂ k := by
    simp only [j, Module.Basis.baseChange_apply, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, map_one]
  let xR : ℝ ⊗[ℚ] H := g (b.baseChange ℝ k)
  let xC : ℂ ⊗[ℚ] H := c (b.baseChange ℂ k)
  have hx : j xR = xC :=
    (hIntertwine (b.baseChange ℝ k)).trans (congrArg c hBasisMap)
  have hCoord : φ.toLinearMap ((b.baseChange ℝ).repr xR i) =
      (b.baseChange ℂ).repr (j xR) i :=
    Module.Basis.map_baseChange_repr (R := ℚ) (S := ℝ) (T := ℂ) b φ.toLinearMap xR i
  rw [hx] at hCoord
  exact hCoord

end HodgeAtoms
