module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- The scalar-first formula for the scaled pullback connection on one summand when
the parameter coordinates are killed by the coefficient derivation. -/
@[blueprint "iritani_z_connection_regular_formula"]
theorem iritaniZConnection_regularFormula (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (u : Fin (L + 1) → T)
    (star : (T ⊗[ℂ] Hℂ[Y]) →+ (T ⊗[ℂ] Hℂ[Y]) →+ (T ⊗[ℂ] Hℂ[Y]))
    (hu : ∀ l, ops.zEuler (u l) = 0) (f : Hℂ[Y] ⊗[ℂ] T) :
    let μ : Hℂ[Y] →ₗ[ℂ] Hℂ[Y] := DirectSum.toModule ℂ ℕ Hℂ[Y]
      (fun n => ((n : ℂ) / 2 - (TopologicalSpace.dim Y.over.left : ℂ) / 2) •
        DirectSum.lof ℂ ℕ (fun k => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) k)) n)
    TensorProduct.comm ℂ Hℂ[Y] T (iritaniZConnection Y φ deg T d ops u star f) =
      z • LinearMap.rTensor Hℂ[Y] ops.zEuler (TensorProduct.comm ℂ Hℂ[Y] T f) -
        star (TensorProduct.comm ℂ Hℂ[Y] T
          (pullbackEulerField T (DirectSum.of _ 2 (complexifiedTangentChernClass Y))
            (quantumPoincareBasis Y φ).1 deg u)) (TensorProduct.comm ℂ Hℂ[Y] T f) +
        z • LinearMap.lTensor T μ (TensorProduct.comm ℂ Hℂ[Y] T f) := by
  intro μ
  rw [iritaniZConnection.eq_def, pullbackZConnection.eq_def]
  dsimp only
  have huVec : LinearMap.lTensor Hℂ[Y] ops.zEuler
      (∑ l, (quantumPoincareBasis Y φ).1 l ⊗ₜ[ℂ] u l) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ => by simp [hu l]
  rw [huVec, map_zero, map_zero, AddMonoidHom.zero_apply, map_zero, add_zero]
  rw [map_sub, map_add, LinearEquiv.apply_symm_apply]
  have hDerivative :
      TensorProduct.comm ℂ Hℂ[Y] T
        (LinearMap.lTensor Hℂ[Y] (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f) =
      z • LinearMap.rTensor Hℂ[Y] ops.zEuler (TensorProduct.comm ℂ Hℂ[Y] T f) := by
    induction f using TensorProduct.inductionOn with
    | tmul v t => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  have hGrading :
      TensorProduct.comm ℂ Hℂ[Y] T (TensorProduct.map μ (LinearMap.mulLeft ℂ z) f) =
      z • LinearMap.lTensor T μ (TensorProduct.comm ℂ Hℂ[Y] T f) := by
    clear hDerivative
    induction f using TensorProduct.inductionOn with
    | tmul v t => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  change _ + TensorProduct.comm ℂ Hℂ[Y] T (TensorProduct.map μ (LinearMap.mulLeft ℂ z) f) -
    _ = _
  rw [hDerivative, hGrading]
  abel

end HodgeAtoms
