module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- The constant term at curve index `0` and bulk monomial `(0, ∅)` is multiplicative for
the raw cone-bulk tensor product, when the curve weight is positive off `0`. -/
theorem coneBulkConstantTerm_mul
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (wt : M →+ ℝ)
    (hwt : ∀ q : M, q ≠ 0 → 0 < wt q)
    (d : {a : ℕ // 0 < a} → ℕ)
    (x y : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :
    coneBulkConstantTerm R S M d (x * y) =
      coneBulkConstantTerm R S M d x * coneBulkConstantTerm R S M d y := by
  have hwt_nonneg : ∀ q : M, 0 ≤ wt q := fun q => by
    by_cases hq : q = 0
    · simp only [hq, map_zero, le_refl]
    · exact le_of_lt (hwt q hq)
  have hcurve : ∀ m m' : AddMonoidAlgebra R M,
      (m * m').coeff 0 = m.coeff 0 * m'.coeff 0 := by
    intro m m'
    have hsum : ∀ {p : M × M}, p ∈ ({(0, 0)} : Finset (M × M)) ↔ p.1 + p.2 = 0 := by
      intro p
      constructor
      · intro hp
        have hp' : p = (0, 0) := Finset.mem_singleton.mp hp
        rw [hp']
        simp
      · intro hp
        have hEq : wt p.1 + wt p.2 = 0 := by
          have h := congrArg wt hp
          simpa using h
        have h12 := (add_eq_zero_iff_of_nonneg (hwt_nonneg p.1) (hwt_nonneg p.2)).mp hEq
        have hp1 : p.1 = 0 := by
          by_contra hne
          exact (ne_of_gt (hwt p.1 hne)) h12.1
        have hp2 : p.2 = 0 := by
          by_contra hne
          exact (ne_of_gt (hwt p.2 hne)) h12.2
        exact Finset.mem_singleton.mpr (Prod.ext hp1 hp2)
    rw [AddMonoidAlgebra.coeff_mul_antidiag m m' 0 {(0, 0)} hsum]
    simp
  have hbulk : ∀ b b' : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R),
      (((MvPolynomial.basisMonomials _ R).tensorProduct
          (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr (b * b') (0, ∅)) =
        (((MvPolynomial.basisMonomials _ R).tensorProduct
            (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr b (0, ∅)) *
          (((MvPolynomial.basisMonomials _ R).tensorProduct
            (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr b' (0, ∅)) := by
    intro b
    induction b using TensorProduct.inductionOn with
    | tmul p e =>
      intro b'
      induction b' using TensorProduct.inductionOn with
      | tmul p' e' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul,
          Module.Basis.tensorProduct_repr_tmul_apply,
          Module.Basis.tensorProduct_repr_tmul_apply,
          Module.Basis.tensorProduct_repr_tmul_apply,
          Module.Basis.exteriorAlgebra_repr_empty,
          Module.Basis.exteriorAlgebra_repr_empty,
          Module.Basis.exteriorAlgebra_repr_empty, map_mul,
          MvPolynomial.basisMonomials_repr_apply,
          MvPolynomial.basisMonomials_repr_apply,
          MvPolynomial.basisMonomials_repr_apply,
          ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq,
          ← MvPolynomial.constantCoeff_eq, map_mul]
        simp only [smul_eq_mul]
        ring
      | add b₁' b₂' ih1 ih2 =>
        simp only [mul_add, map_add, Finsupp.add_apply, ih1, ih2, mul_add]
    | add b₁ b₂ ih1 ih2 =>
      intro b'
      simp only [add_mul, map_add, Finsupp.add_apply, ih1, ih2, add_mul]
  have hpure : ∀ (s s' : S) (m m' : AddMonoidAlgebra R M)
      (b b' : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)),
      coneBulkConstantTerm R S M d (((s ⊗ₜ[R] m) ⊗ₜ[R] b) * ((s' ⊗ₜ[R] m') ⊗ₜ[R] b')) =
        coneBulkConstantTerm R S M d ((s ⊗ₜ[R] m) ⊗ₜ[R] b) *
          coneBulkConstantTerm R S M d ((s' ⊗ₜ[R] m') ⊗ₜ[R] b') := by
    intro s s' m m' b b'
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      coneBulkConstantTerm_tmul, coneBulkConstantTerm_tmul, coneBulkConstantTerm_tmul,
      hbulk, hcurve, smul_mul_assoc, mul_smul_comm, ← mul_smul]
    congr 1
    ring
  have hmul_add : ∀ a b c : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)),
      a * (b + c) = a * b + a * c := by
    intro a b c
    simp [HMul.hMul, Mul.mul]
  have hadd_mul : ∀ a b c : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)),
      (a + b) * c = a * c + b * c := by
    intro a b c
    simp [HMul.hMul, Mul.mul]
  induction x using TensorProduct.inductionOn generalizing y with
  | tmul a b =>
    induction a using TensorProduct.inductionOn with
    | tmul s m =>
      induction y using TensorProduct.inductionOn with
      | tmul a' b' =>
        induction a' using TensorProduct.inductionOn with
        | tmul s' m' => exact hpure s s' m m' b b'
        | add a₁' a₂' ha1' ha2' =>
          rw [TensorProduct.add_tmul, hmul_add, map_add, ha1', ha2', map_add, mul_add]
      | add y₁ y₂ hy1 hy2 =>
        rw [hmul_add, map_add, hy1, hy2, map_add, mul_add]
    | add a₁ a₂ ha1 ha2 =>
      rw [TensorProduct.add_tmul, hadd_mul, map_add, ha1, ha2, map_add, add_mul]
  | add x₁ x₂ hx1 hx2 =>
    rw [hadd_mul, map_add, hx1, hx2, map_add, add_mul]

end HodgeAtoms.BlowupCoefficientRings
