module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import Mathlib.Tactic

public section
open scoped LaurentPolynomial
namespace HodgeAtoms.QRR

variable {H : Type} [Ring H] [Algebra ℂ H]

/-- Removing the rank monomial from a single Euler factor evaluates
the normalized Chern polynomial at the inverse Laurent variable. -/
theorem normalized_single_factor (α : ℤ) (hα : α ≠ 0) (r : ℕ)
    (c : ℕ → H) (tc : Polynomial H)
    (htc : ∀ i, tc.coeff i = ((α : ℂ)⁻¹)^i • c i)
    (hc : ∀ i, r < i → c i = 0)
    (ev : Polynomial H →+* H[T;T⁻¹])
    (hev : ∀ i a, ev (Polynomial.monomial i a) = AddMonoidAlgebra.single (-(i : ℤ)) a) :
    (∑ i ∈ Finset.range (r+1), LaurentPolynomial.C (((α : ℂ)^(r-i)) • c i) *
      LaurentPolynomial.T ((r-i : ℕ) : ℤ)) *
      AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
        (equivariantEulerFactor α (-(r : ℤ))) = ev tc := by
  have hd : tc.natDegree ≤ r := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [htc, hc i hi, smul_zero]
  rw [equivariantEulerFactor_def, ← LaurentPolynomial.single_eq_C_mul_T _ (-(r : ℤ)),
    AddMonoidAlgebra.map_single, Finset.sum_mul, tc.as_sum_range' (r+1) (by omega), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir := Finset.mem_range.mp hi
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have hs : (α : ℂ)^(-(r : ℤ)) * (α : ℂ)^(r-i) = ((α : ℂ)⁻¹)^i := by
    rw [zpow_neg, zpow_natCast, inv_pow]
    field_simp
    rw [← pow_add]
    congr 1
    omega
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single, hev, htc]
  change AddMonoidAlgebra.single _ (_ * algebraMap ℂ H _) = _
  rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul, hs,
    show ((r-i : ℕ) : ℤ) + -(r : ℤ) = -(i : ℤ) by omega]

/-- A scalar Laurent polynomial remains central after extending coefficients. -/
theorem scalar_laurent_central (p : ℂ[T;T⁻¹]) (q : H[T;T⁻¹]) :
    Commute (AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom p) q := by
  induction p using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    rw [AddMonoidAlgebra.map_add]
    exact hx.add_left hy
  | C_mul_T n a =>
    induction q using LaurentPolynomial.induction_on' with
    | add x y hx hy => exact hx.add_right hy
    | C_mul_T m b =>
      rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.map_single]
      unfold Commute SemiconjBy
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_comm]
      exact congrArg (AddMonoidAlgebra.single _) (Algebra.commutes a b)

/-- Multiply normalized factors without assuming the cohomology ring commutative. -/
theorem normalized_factor_product {I : Type} (l : List I)
    (Y : I → H[T;T⁻¹]) (R : I → ℂ[T;T⁻¹]) (P : I → Polynomial H)
    (ev : Polynomial H →+* H[T;T⁻¹])
    (h : ∀ i, Y i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (R i) = ev (P i)) :
    (l.map Y).prod * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
      (l.map R).prod = ev (l.map P).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, map_one]
    exact AddMonoidAlgebra.map_one (algebraMap ℂ H)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hm (x y : ℂ[T;T⁻¹]) :
        AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (x * y) =
          AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom x *
            AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom y :=
      AddMonoidAlgebra.map_mul (algebraMap ℂ H) x y
    rw [hm, map_mul, ← h, ← ih, mul_assoc, mul_assoc,
      ← mul_assoc (l.map Y).prod, ← (scalar_laurent_central (R i) (l.map Y).prod).eq,
      mul_assoc]

end HodgeAtoms.QRR
