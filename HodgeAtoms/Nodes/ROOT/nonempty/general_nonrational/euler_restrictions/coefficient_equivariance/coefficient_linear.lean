module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- For an `R`-linear endomorphism `κ` of `V ⊗ R` (with the `R`-action transported through tensor
commutation) and a `K`-linear map `Φ : V ⊗ R → V`, the map `v ↦ Φ (κ (v ⊗ 1))` is `K`-linear. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.coefficient_linear"]
theorem restrictedCoefficient_isLinear
    (κ : letI : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
      (V ⊗[K] R) →ₗ[R] (V ⊗[K] R))
    (Φ : V ⊗[K] R → V) (hadd : ∀ a b, Φ (a + b) = Φ a + Φ b)
    (hsmul : ∀ (r : K) t, Φ (r • t) = r • Φ t) :
    letI : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
    IsLinearMap K (fun v : V => Φ (κ (v ⊗ₜ[K] (1 : R)))) := by
  let _ : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
  have hsc (r : K) (u : V ⊗[K] R) : (algebraMap K R r) • u = r • u := by
    induction u using TensorProduct.inductionOn with
    | tmul x a =>
      have h1 : (algebraMap K R r) • (x ⊗ₜ[K] a) = x ⊗ₜ[K] ((algebraMap K R r) * a) := by
        change TensorProduct.comm K R V
            ((algebraMap K R r) • ((TensorProduct.comm K R V).symm (x ⊗ₜ[K] a))) = _
        rw [TensorProduct.comm_symm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
          smul_eq_mul]
      rw [h1, ← Algebra.smul_def, TensorProduct.tmul_smul]
    | add a b ha hb => rw [smul_add, smul_add, ha, hb]
  refine IsLinearMap.mk (fun a b => ?_) (fun r a => ?_)
  · simp only [TensorProduct.add_tmul, map_add, hadd]
  · have h1 : (r • a) ⊗ₜ[K] (1 : R) = (algebraMap K R r) • (a ⊗ₜ[K] (1 : R)) := by
      rw [hsc, TensorProduct.smul_tmul']
    change Φ (κ ((r • a) ⊗ₜ[K] (1 : R))) = r • Φ (κ (a ⊗ₜ[K] (1 : R)))
    rw [h1, map_smul, hsc, hsmul]

end HodgeAtoms
