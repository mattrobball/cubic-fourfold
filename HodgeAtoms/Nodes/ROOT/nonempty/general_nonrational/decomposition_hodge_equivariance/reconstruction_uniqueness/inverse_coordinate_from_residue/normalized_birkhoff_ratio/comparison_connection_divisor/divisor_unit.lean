module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.unit_column_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.divisor_star_matrix

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- Evaluating the divisor equation on the constant basis columns reads the star matrix. -/
@[blueprint "HodgeAtoms.divisorStarMatrix_unit"]
theorem divisorStarMatrix_unit
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (wt : (Λ × ℤ) →+ ℂ) (curveWt : Wdeg →+ ℂ)
    (hcurveWt : ∀ (d : Wdeg) (k : ℤ), wt (d.val, k) = curveWt d)
    (ξ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hξ_even : ∀ q, ξ q ≠ 0 → Even q)
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_supp : ∀ l m, l.1 ∉ Wdeg → τ l m = 0)
    (hτ_par : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (MD : Matrix (Fin N) (Fin N) (𝒮(p, eW, A∞)))
    (hMD_coef : ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((MD o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0)
    (v : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (e : K ≃ Fin N)
    (b₀ : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hb₀ : b = b₀.reindex e)
    (hv : ∀ j l m, v j l m = if l = 0 ∧ m = 0 then Polynomial.C (b₀ j) else 0)
    (hfin_v : ∀ (j : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v j s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξ τ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (u : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p u * q)
    ∀ i j d u k,
      coefW (MD (e i) (e j)) d u k 0 = sgn u (deg (e i)) *
        b₀.repr ((divisorVPrime Y degK ex ch b deg B cor wt ξ τ (v j) (d.val,k) u).coeff 0) i := by
  intro RW coefW sgn
  subst b
  let U : Matrix (Fin N) K RW := fun o j => if o = e j then 1 else 0
  have hvout : ∀ j l m, l.1 ∉ Wdeg → v j l m = 0 := fun j l m hl => by
    rw [hv, ite_eq_right fun h => hl (by rw [h.1]; exact Wdeg.zero_mem)]
  have hU := unitColumn_matrix_coeff Wdeg eW p e b₀ deg
  have hdiv := divisorVPrime_eq_matrix_deriv_add_mul Y Wdeg eW hpos hfin_eW p degK hp
    ex ch (b₀.reindex e) deg hb B cor hIn wt curveWt hcurveWt ξ hξ_even τ hτ_supp hτ_par
    hexMem MD hMD_coef v hvout U (fun o j d u k z => by rw [hv]; exact hU o j d u k z) hfin_v
  let emb : ℂ →+* A∞ := (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp LaurentPolynomial.C
  let D := eulerWeightOp p eW emb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
  have hD : D 1 = 0 := by
    have hh := eulerWeightOp_mul p eW emb
      (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ))) (1 : RW) 1
    simp only [one_mul, mul_one] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  intro i j d u k
  have hmul : (MD * U) (e i) j = MD (e i) (e j) := by
    rw [Matrix.mul_apply]
    simp [U]
  have he : D (U (e i) j) = 0 := by dsimp only [U]; split; exact hD; exact map_zero _
  have hz : (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D (U (e i) j) = 0 := by
    rw [he]
    apply NovikovSeries.ext
    intro d₀
    apply SuperMvPowerSeries.ext
    funext u₀
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, NovikovSeries.coeff_zero,
      SuperMvPowerSeries.coeff_zero, smul_zero]
  have h0 := hdiv.2 (e i) j d u k 0
  change coefW (((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D (U (e i) j)) + (MD * U) (e i) j) d u k 0 = _ at h0
  rw [hz, zero_add, hmul] at h0
  refine h0.trans ?_
  simp [sgn]
end HodgeAtoms
