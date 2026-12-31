module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import Mathlib.Algebra.MonoidAlgebra.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.bulk_vanishing

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A derivation whose values on scalars, curve monomials and bulk generators are known is
known on every element of the cone-bulk polynomial algebra. -/
theorem derivation_canonical_cone_bulk
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) {T : Type*} [Ring T] [Algebra R T]
    (f : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d →ₐ[R] T)
    (D : T →ₗ[R] T) (hmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (φ : S →ₗ[R] S) (χ : M → R) (Dm : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M)
    (hDm : ∀ c, Dm (AddMonoidAlgebra.single c (1 : R)) = χ c • AddMonoidAlgebra.single c (1 : R))
    (hs : ∀ s : S, D (f ((s ⊗ₜ[R] 1) ⊗ₜ[R] 1)) = f ((φ s ⊗ₜ[R] 1) ⊗ₜ[R] 1))
    (hQ : ∀ c : M, D (f ((1 ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1)) =
      χ c • f ((1 ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1))
    (hb : ∀ k, D (f ((1 ⊗ₜ[R] 1) ⊗ₜ[R] natBulkGenerator R d k)) = 0)
    (p : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d) :
    D (f p) = f (TensorProduct.map (TensorProduct.map φ LinearMap.id) LinearMap.id p +
      TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id p) := by
  have hbulk : ∀ bb : NatBulkSuperPolynomialAlgebra R d,
      D (f ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] bb)) = 0 := fun bb =>
    bulkPoly_derivation_eq_zero d (f.comp Algebra.TensorProduct.includeRight) D hmul
      (fun k => hb k) bb
  have hcurve : ∀ m : AddMonoidAlgebra R M,
      D (f ((1 ⊗ₜ[R] m) ⊗ₜ[R] 1)) = f ((1 ⊗ₜ[R] Dm m) ⊗ₜ[R] 1) := by
    intro m
    induction m using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
    | single c r =>
      have h1 : AddMonoidAlgebra.single c r = r • AddMonoidAlgebra.single c (1 : R) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, hDm]
      simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, hQ]
  induction p using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | tmul α bb =>
    induction α using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, hx, hy]
      abel
    | tmul s m =>
      have hfac : (s ⊗ₜ[R] m) ⊗ₜ[R] bb =
          ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : NatBulkSuperPolynomialAlgebra R d)) *
            (((1 : S) ⊗ₜ[R] m) ⊗ₜ[R] (1 : NatBulkSuperPolynomialAlgebra R d)) *
            ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] bb) := by
        rw [Algebra.TensorProduct.one_def (R := R) (A := S) (B := AddMonoidAlgebra R M)]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hfac' : ∀ (s' : S) (m' : AddMonoidAlgebra R M), (s' ⊗ₜ[R] m') ⊗ₜ[R] bb =
          ((s' ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : NatBulkSuperPolynomialAlgebra R d)) *
            (((1 : S) ⊗ₜ[R] m') ⊗ₜ[R] (1 : NatBulkSuperPolynomialAlgebra R d)) *
            ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] bb) := by
        intro s' m'
        rw [Algebra.TensorProduct.one_def (R := R) (A := S) (B := AddMonoidAlgebra R M)]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_add]
      rw [hfac' s m, hfac' (φ s) m, hfac' s (Dm m)]
      simp only [map_mul, hmul, hs, hcurve, hbulk, mul_zero, add_zero, add_mul]

end HodgeAtoms
