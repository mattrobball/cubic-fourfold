module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.TensorProduct.Free

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The operator `z D + v ⋆` on `A ⊗ V`, written with the factors of the tensor product exchanged as
in the pulled-back connections: on `a ⊗ x` it is `z D(a) ⊗ x + v ⋆ (a ⊗ x)`. -/
theorem connection_operator_tmul {R A V : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V]
    [Module R V] (z : A) (D : A →ₗ[R] A) (star : (A ⊗[R] V) →+ (A ⊗[R] V) →+ (A ⊗[R] V))
    (v : A ⊗[R] V) (a : A) (x : V) :
    (TensorProduct.comm R A V).symm
        ((LinearMap.lTensor V (LinearMap.mulLeft R z ∘ₗ D))
            (TensorProduct.comm R A V (a ⊗ₜ[R] x)) +
          (TensorProduct.comm R V A).symm
            (star v (TensorProduct.comm R V A (TensorProduct.comm R A V (a ⊗ₜ[R] x))))) =
      (z * D a) ⊗ₜ[R] x + star v (a ⊗ₜ[R] x) := by
  have h : ∀ y : A ⊗[R] V,
      (TensorProduct.comm R A V).symm ((TensorProduct.comm R V A).symm y) = y := fun y => by
    induction y with
    | tmul a x => rfl
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  rw [map_add, h]
  rfl

/-- The coordinates of `z D + v ⋆` on multiples of basis vectors after a ring homomorphism `ρ` for
which multiplication by `v` is linear in the second factor. -/
theorem connection_operator_coordinates {R A V S ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup V]
    [Module R V] [CommRing S] [Fintype ι] [DecidableEq ι] (φ : Module.Basis ι R V) (ρ : A →+* S)
    (z : A) (D : A →ₗ[R] A) (star : (A ⊗[R] V) →+ (A ⊗[R] V) →+ (A ⊗[R] V)) (v : A ⊗[R] V)
    (hstar : ∀ (a : A) (q p : ι), ρ ((Algebra.TensorProduct.basis A φ).repr
        (star v (a ⊗ₜ[R] φ q)) p) =
      ρ a * ρ ((Algebra.TensorProduct.basis A φ).repr (star v ((1 : A) ⊗ₜ[R] φ q)) p))
    (T : (A ⊗[R] V) → (A ⊗[R] V))
    (hT : ∀ (a : A) (x : V), T (a ⊗ₜ[R] x) = (z * D a) ⊗ₜ[R] x + star v (a ⊗ₜ[R] x))
    (a : A) (p q : ι) :
    ρ ((Algebra.TensorProduct.basis A φ).repr (T (a • Algebra.TensorProduct.basis A φ q)) p) =
      (if p = q then ρ z * ρ (D a) else 0) +
        ρ a * ρ ((Algebra.TensorProduct.basis A φ).repr (star v ((1 : A) ⊗ₜ[R] φ q)) p) := by
  have h1 : a • Algebra.TensorProduct.basis A φ q = a ⊗ₜ[R] φ q := by
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, hT, map_add, Finsupp.add_apply, map_add, hstar]
  congr 1
  have h2 : (z * D a) ⊗ₜ[R] φ q = (z * D a) • Algebra.TensorProduct.basis A φ q := by
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h2, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  by_cases h : p = q
  · rw [ite_eq_left h, ite_eq_left h.symm, map_mul]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, map_zero]

/-- An operator on `M × (K → N)` acting on each summand separately has a block diagonal matrix. -/
theorem connection_operator_sum {A S M N K ι κ : Type*} [Ring A] [CommRing S] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] [Fintype K] [DecidableEq K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Module.Basis ι A M) (γ : Module.Basis κ A N)
    (ρ : A →+* S) (δ : A → A) (z' : S) (TM : M → M) (TN : K → N → N) (hTN : ∀ j, TN j 0 = 0)
    (hTM : TM 0 = 0) (B : Matrix ι ι S) (C : K → Matrix κ κ S)
    (hB : ∀ (a : A) (p q : ι), ρ (β.repr (TM (a • β q)) p) =
      (if p = q then z' * ρ (δ a) else 0) + ρ a * B p q)
    (hC : ∀ (j : K) (a : A) (p q : κ), ρ (γ.repr (TN j (a • γ q)) p) =
      (if p = q then z' * ρ (δ a) else 0) + ρ a * C j p q)
    (a : A) (p q : ι ⊕ (Σ _ : K, κ)) :
    ρ ((β.prod (Pi.basis fun _ : K => γ)).repr
        ((fun x : M × (K → N) => (TM x.1, fun j => TN j (x.2 j)))
          (a • (β.prod (Pi.basis fun _ : K => γ)) q)) p) =
      (if p = q then z' * ρ (δ a) else 0) +
        ρ a * Matrix.fromBlocks B 0 0 (Matrix.blockDiagonal' C) p q := by
  rcases q with q | ⟨j, q⟩ <;> rcases p with p | ⟨i, p⟩
  · have h := hB a p q
    simpa [Module.Basis.prod_apply, Sum.inl_injective.eq_iff] using h
  · simp [Module.Basis.prod_apply, Pi.basis_repr, hTN]
  · simp [Module.Basis.prod_apply, hTM]
  · by_cases hij : i = j
    · subst hij
      have h := hC i a p q
      simpa [Module.Basis.prod_apply, Pi.basis_repr, Matrix.blockDiagonal'_apply_eq] using h
    · have h1 : Matrix.blockDiagonal' C ⟨i, p⟩ ⟨j, q⟩ = 0 :=
        Matrix.blockDiagonal'_apply_ne C p q hij
      simp [Module.Basis.prod_apply, Pi.basis_repr, hij, hTN, h1]

end HodgeAtoms
