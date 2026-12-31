module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_flow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.negative.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.laurent
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.contraction
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_order
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.terms.api
public section
open scoped Classical LaurentPolynomial
namespace HodgeAtoms
open QRR

/-- The signed Novikov shift gives a sharp upper bound for all lambda
exponents, including the unstable terms of the twisted big J-function. -/
theorem centerTwistedBigJ_above {Γ J H : Type} [Zero Γ] [LinearOrder J]
    [Fintype J] [Ring H] [Algebra ℂ H] [Module ℚ H]
    (φ : Module.Basis J ℂ H) (deg : J → ℕ) (dual : J → H) (e : H[T;T⁻¹])
    (cor : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (R : ℂ[T;T⁻¹]) (ρ : ℤ) (d : Γ) (hρ : d = 0 → ρ = 0)
    (hcor : ∀ n a k, ∃ p : Polynomial ℂ, cor n d a k = R *
      (LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ)) *
        polyInvLambdaToLaurent p)
    (hY : ∀ b i, ∃ γ : Polynomial ℂ, AddMonoidAlgebra.map (φ.coord b).toAddMonoidHom
      (LaurentPolynomial.C (dual i) * e) * R = polyInvLambdaToLaurent γ)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (m : ↥U →₀ ℕ) (k p : ℤ)
    (hp : m.sum (fun u n => (n : ℤ) * bulkLam u.1) - ρ < p) :
    (twistedBigJCoefficient φ deg dual e cor d
      (m.embDomain (Function.Embedding.subtype _)) k).coeff p = 0 := by
  let M := m.sum (fun u n => (n : ℤ) * bulkLam u.1)
  change M - ρ < p at hp
  by_cases hk : 0 ≤ k
  · rw [twistedBigJCoefficient_of_nonneg _ _ _ _ _ _ _ _ hk,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add (0 : H))
    · split
      · rename_i h
        have hm : m = 0 := by simpa using h.2.1
        have h0 : M = 0 := by simp [M, hm]
        have := hρ h.1
        simp [LaurentPolynomial.coeff_one, show p ≠ 0 by omega]
      · simp
    · refine Finset.sum_eq_zero fun a _ => ?_
      split
      · rename_i h
        have hh := hρ h.1
        have ha := congrArg (fun f : (J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ => Finsupp.sum f (fun u n => (n : ℤ) * bulkLam u)) h.2.1
        rw [Finsupp.sum_embDomain, Finsupp.sum_single_index (by simp)] at ha
        have he : M = (ofLex (ofLex a).2).2 := by simpa [M, bulkLam] using ha
        exact Classical.byContradiction fun hn => (not_le.mpr (show (ofLex (ofLex a).2).2 < p by omega))
          (laurentCoeffLE_C_mul_T _ _ _ hn)
      · simp
  let q := (-k-1).toNat
  rw [show k = -(q : ℤ) - 1 by dsimp [q]; omega, show p = M + (p - M) by omega,
    centerTwistedBigJ_neg]
  dsimp only
  split
  · rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ fun l _ => ?_
  apply φ.repr.injective
  ext b
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨γ,hγ⟩ := hY b i
  let a := Fin.snoc (α := fun _ => H) (fun j => φ (bulkCls (l.get j).1)) (φ i)
  let t := Fin.snoc (α := fun _ => ℕ) (fun j => bulkPow (l.get j).1) q
  obtain ⟨P,hP⟩ := hcor (l.length+1) a t
  rw [hP]
  let A := φ.coord b
  let Y := LaurentPolynomial.C (dual i) * e
  have aux (n : ℕ) (s : ℂ) :
      A ((((-1 : H[T;T⁻¹]) ^ n * Y) *
        AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
          (LaurentPolynomial.C s * (R *
            (LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ)) *
            polyInvLambdaToLaurent P))).coeff (p - M)) = 0 := by
    have hs : AddMonoidAlgebra.map A.toAddMonoidHom ((-1 : H[T;T⁻¹]) ^ n * Y) =
        (-1 : ℂ[T;T⁻¹]) ^ n * AddMonoidAlgebra.map A.toAddMonoidHom Y := by
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      split <;> simp [AddMonoidAlgebra.map_neg]
    have eq : AddMonoidAlgebra.map A.toAddMonoidHom
        (((-1 : H[T;T⁻¹]) ^ n * Y) *
          AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
            (LaurentPolynomial.C s * (R *
              (LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ)) *
              polyInvLambdaToLaurent P))) =
        LaurentPolynomial.C (s * (-1 : ℂ) ^ (-ρ)) *
          polyInvLambdaToLaurent ((-1 : Polynomial ℂ) ^ n * (γ * P)) *
            LaurentPolynomial.T (-ρ) := by
      rw [laurent_map_mul_scalar, hs, map_mul, map_mul, map_pow, map_neg, map_one,
        map_mul, ← hγ]
      dsimp only [A, Y]
      ring
    have h := congrArg (fun z : ℂ[T;T⁻¹] => z.coeff (p - M)) eq
    rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply, LaurentPolynomial.coeff_mul_T,
      LaurentPolynomial.coeff_C_mul, polyInvLambdaToLaurent_coeff_eq_zero_of_pos _ (by omega),
      mul_zero] at h
    exact h
  exact aux _ _

end HodgeAtoms
