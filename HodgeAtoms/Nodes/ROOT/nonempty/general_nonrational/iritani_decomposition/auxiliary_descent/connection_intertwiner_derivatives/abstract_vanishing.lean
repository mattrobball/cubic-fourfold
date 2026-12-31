module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.operator_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.residue_vanishing

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

universe v w

/-- Let a coefficient ring carry the operators of a cone-bulk Laurent completion, let two base
points have coordinates killed by the Euler operator of `z`, and let a linear equivalence commute
with the scalars and intertwine the derivation along a character with the two connections defined
by products having right units. Then both products by the derivative of the base point vanish,
both derivatives vanish, and the equivalence and its inverse commute with the derivation. -/
theorem laurentOperators_intertwiner_vanishing
    {R : Type} [Ring R] [Algebra ℂ R] [τ : TopologicalSpace R]
    {C : Type} [AddCommMonoid C] {db : {k : ℕ // 0 < k} → ℕ}
    {z a : R} {Q : C → R} {b : {k : ℕ // 0 < k} → R}
    (ops : LaurentConeBulkOperators R C db z a Q b) (χ : C →+ ℂ)
    {HX HZ : Type v} {HXt K : Type*} [AddCommGroup HX] [Module ℂ HX] [AddCommGroup HZ] [Module ℂ HZ]
    [AddCommGroup HXt] [Module ℂ HXt] [DecidableEq K]
    {ιX ιZ : Type w} [Fintype ιX] [DecidableEq ιX] [Fintype ιZ] [DecidableEq ιZ]
    (bX : Module.Basis ιX ℂ HX) (bZ : Module.Basis ιZ ℂ HZ)
    (aX : ιX → R) (aZ : K → ιZ → R)
    (hX : ∀ i, ops.zEuler (aX i) = 0) (hZ : ∀ j i, ops.zEuler (aZ j i) = 0)
    (mX : (R ⊗[ℂ] HX) →+ (R ⊗[ℂ] HX) →+ (R ⊗[ℂ] HX))
    (mZ : K → (R ⊗[ℂ] HZ) →+ (R ⊗[ℂ] HZ) →+ (R ⊗[ℂ] HZ))
    (eX : HX) (eZ : HZ)
    (hunitX : ∀ v, mX v (1 ⊗ₜ[ℂ] eX) = v) (hunitZ : ∀ j v, mZ j v (1 ⊗ₜ[ℂ] eZ) = v)
    (Ψ : HXt ⊗[ℂ] R ≃ₗ[ℂ] (HX ⊗[ℂ] R) × (K → HZ ⊗[ℂ] R))
    (hΨ : ∀ (f : R) (y : HXt ⊗[ℂ] R), Ψ (LinearMap.lTensor HXt (LinearMap.mulLeft ℂ f) y) =
      (LinearMap.lTensor HX (LinearMap.mulLeft ℂ f) (Ψ y).1,
        fun j => LinearMap.lTensor HZ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j))) :
    let uX : HX ⊗[ℂ] R := ∑ i, bX i ⊗ₜ[ℂ] aX i
    let uZ (j : K) : HZ ⊗[ℂ] R := ∑ i, bZ i ⊗ₜ[ℂ] aZ j i
    let swapX := TensorProduct.comm ℂ HX R
    let swapZ := TensorProduct.comm ℂ HZ R
    let starX (v w : HX ⊗[ℂ] R) := swapX.symm (mX (swapX v) (swapX w))
    let starZ (j : K) (v w : HZ ⊗[ℂ] R) := swapZ.symm (mZ j (swapZ v) (swapZ w))
    let d := ops.curveDerivation χ 0
    let dX := LinearMap.lTensor HX d
    let dZ := LinearMap.lTensor HZ d
    let dXt := LinearMap.lTensor HXt d
    let zX := LinearMap.lTensor HX (LinearMap.mulLeft ℂ z)
    let zZ := LinearMap.lTensor HZ (LinearMap.mulLeft ℂ z)
    let zXt := LinearMap.lTensor HXt (LinearMap.mulLeft ℂ z)
    (∀ u, Ψ (zXt (dXt u)) =
      (zX (dX (Ψ u).1) + starX (dX uX) (Ψ u).1,
        fun j => zZ (dZ ((Ψ u).2 j)) + starZ j (dZ (uZ j)) ((Ψ u).2 j))) →
    (∀ w, starX (dX uX) w = 0) ∧
    (∀ j w, starZ j (dZ (uZ j)) w = 0) ∧
    dX uX = 0 ∧ (∀ j, dZ (uZ j) = 0) ∧
    (∀ u, Ψ (dXt u) = (dX (Ψ u).1, fun j => dZ ((Ψ u).2 j))) ∧
    (∀ w : (HX ⊗[ℂ] R) × (K → HZ ⊗[ℂ] R),
      Ψ.symm (dX w.1, fun j => dZ (w.2 j)) = dXt (Ψ.symm w)) := by
  obtain ⟨degA, laur, degC, wt, data, e', hEZ, hDcoeff, hzcoeff, hsep, hzInj⟩ :=
    laurentConeBulk_operator_coefficients ops
  intro uX uZ swapX swapZ starX starZ d dX dZ dXt zX zZ zXt H
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  -- The derivative of a `z`-independent coefficient has no coefficient away from the residue.
  have hP1 : ∀ x : R, ops.zEuler x = 0 → ∀ q mb j t, j ≠ 0 →
      laur.presentation.coefficient j t (coneBulkCoefficient data q mb (e' (d x))) = 0 := by
    intro x hx q mb j t hj
    have h9 := hEZ x q mb j t
    rw [hx] at h9
    simp only [map_zero] at h9
    have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    have h10 := (mul_eq_zero.mp h9.symm).resolve_left hj0
    rw [hDcoeff χ x q mb j t, h10, mul_zero]
  have hunitX' : ∀ v, starX v (eX ⊗ₜ[ℂ] (1 : R)) = v := by
    intro v
    show swapX.symm (mX (swapX v) (swapX (eX ⊗ₜ[ℂ] (1 : R)))) = v
    rw [TensorProduct.comm_tmul, hunitX, LinearEquiv.symm_apply_apply]
  have hunitZ' : ∀ j v, starZ j v (eZ ⊗ₜ[ℂ] (1 : R)) = v := by
    intro j v
    show swapZ.symm (mZ j (swapZ v) (swapZ (eZ ⊗ₜ[ℂ] (1 : R)))) = v
    rw [TensorProduct.comm_tmul, hunitZ, LinearEquiv.symm_apply_apply]
  have h0X : ∀ w, starX 0 w = 0 := by
    intro w
    show swapX.symm (mX (swapX 0) (swapX w)) = 0
    simp only [map_zero, AddMonoidHom.zero_apply]
  have h0Z : ∀ j w, starZ j 0 w = 0 := by
    intro j w
    show swapZ.symm (mZ j (swapZ 0) (swapZ w)) = 0
    simp only [map_zero, AddMonoidHom.zero_apply]
  refine intertwiner_residue_vanishing z d
    (fun a => ∀ q mb t,
      laur.presentation.coefficient 0 t (coneBulkCoefficient data q mb (e' a)) = 0)
    (fun a => ∀ q mb j t, j ≠ 0 →
      laur.presentation.coefficient j t (coneBulkCoefficient data q mb (e' a)) = 0)
    ?_ ?_ hzInj bX bZ aX aZ (fun i => hP1 _ (hX i)) (fun j i => hP1 _ (hZ j i))
    starX starZ (eX ⊗ₜ[ℂ] (1 : R)) (eZ ⊗ₜ[ℂ] (1 : R)) hunitX' hunitZ' h0X h0Z Ψ.toEquiv
    (fun u => hΨ z u) H
  · intro a h0 h1
    refine hsep a fun q mb j t => ?_
    by_cases hj : j = 0
    · subst hj
      exact h0 q mb t
    · exact h1 q mb j t hj
  · intro a q mb t
    have h3 := hzcoeff a q mb 0 t
    rwa [if_pos rfl] at h3

end HodgeAtoms
