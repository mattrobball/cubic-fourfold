module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.api

/-!
The coefficients of the pairing `(f(-z), g(z))`.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The value of the pairing on two monomials in `z`. -/
private theorem zPoincarePairing_monomial (Y : SmoothProjectiveComplexVariety)
    (a b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (n m : ℕ) :
    zPoincarePairing Y (Polynomial.monomial n a) (Polynomial.monomial m b) =
      ordinaryPoincarePairing Y a b • ((-1 : Polynomial ℂ) ^ n * Polynomial.X ^ (n + m)) := by
  rw [zPoincarePairing_def, ordinaryPoincarePairing_eq_tauCeti]
  have hmon : ∀ (k : ℕ) (c : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      polyEquivTensor ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (Polynomial.monomial k c) = c ⊗ₜ[ℂ] (Polynomial.X ^ k) := by
    intro k c
    rw [polyEquivTensor_apply, Polynomial.eval₂_monomial]
    simp [Algebra.TensorProduct.tmul_pow]
  rw [hmon, hmon]
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy, map_add,
      LinearMap.add_apply, add_smul]
  | of p x =>
    refine (gradedPairingExtension_of_tmul _ _ _ p x (Polynomial.X ^ n) b (Polynomial.X ^ m)).trans ?_
    congr 1
    simp only [AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X, LinearMap.id_apply, ite_self]
    rw [neg_pow, pow_add, mul_assoc]

/-- The coefficient of `(f(-z), g(z))` at `z^k` is the alternating sum of the Poincaré pairings
of the coefficients of `f` and `g`. -/
theorem zPoincarePairing_coeff (Y : SmoothProjectiveComplexVariety)
    (f g : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (k : ℕ) :
    (zPoincarePairing Y f g).coeff k = ∑ q ∈ Finset.antidiagonal k,
      (-1 : ℂ) ^ q.1 * ordinaryPoincarePairing Y (f.coeff q.1) (g.coeff q.2) := by
  have hadd : ∀ f f' g, zPoincarePairing Y (f + f') g =
      zPoincarePairing Y f g + zPoincarePairing Y f' g := by
    intro f f' g
    simp only [zPoincarePairing_def, map_add, LinearMap.add_apply]
  have hadd' : ∀ f g g', zPoincarePairing Y f (g + g') =
      zPoincarePairing Y f g + zPoincarePairing Y f g' := by
    intro f g g'
    simp only [zPoincarePairing_def, map_add]
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' =>
    rw [hadd, Polynomial.coeff_add, hf, hf', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Polynomial.coeff_add, map_add, LinearMap.add_apply, mul_add]
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add g g' hg hg' =>
      rw [hadd', Polynomial.coeff_add, hg, hg', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Polynomial.coeff_add, map_add, mul_add]
    | monomial m b =>
      rw [zPoincarePairing_monomial, Polynomial.coeff_smul,
        show ((-1 : Polynomial ℂ) ^ n) = Polynomial.C ((-1 : ℂ) ^ n) by simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, smul_eq_mul]
      by_cases h : k = n + m
      · rw [Finset.sum_eq_single (n, m)]
        · simp [h, mul_comm]
        · intro q hq hne
          rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          by_cases h1 : n = q.1
          · have h2 : m ≠ q.2 := by
              intro h2
              exact hne (Prod.ext h1.symm h2.symm)
            simp [h2]
          · simp [h1]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr h.symm) hnot
      · rw [Finset.sum_eq_zero]
        · simp [h]
        · intro q hq
          have hq' := Finset.mem_antidiagonal.mp hq
          rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          by_cases h1 : n = q.1
          · have h2 : m ≠ q.2 := by omega
            simp [h2]
          · simp [h1]

end HodgeAtoms
