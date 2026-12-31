module

public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public section
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Left multiplication by a matrix supported at the origin commutes with
loop substitution even when its index differs from the bulk index. -/
theorem loopBulkSubstitution_const_mul_of_map_origin
    {D K J : Type} [Fintype J] [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (C M₁ M₂ : Matrix J J (𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))))
    (hC : C.map (fun a => NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id _ _) ((a.coeff 0).coeff 0))) = C)
    (hsub : ∀ i j, IsLoopBulkSubstitution p e u (M₁ i j) (M₂ i j)) :
    ∀ i j, IsLoopBulkSubstitution p e u ((C * M₁) i j) ((C * M₂) i j) := by
  have hc (M : Matrix J J (𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))))
      (i j : J) (d : D) (m : K →₀ ℕ) :
      (((C * M) i j).coeff d).coeff m =
        ∑ l : J, ((C i l).coeff 0).coeff 0 * ((M l j).coeff d).coeff m := by
    rw [Matrix.mul_apply, NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have he := congrArg (fun A => A i l) hC
    change NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id _ _)
      (((C i l).coeff 0).coeff 0)) = C i l at he
    conv_lhs => rw [← he]
    rw [NovikovSeries.coeff_single_zero_mul, SuperMvPowerSeries.coeff_C_mul]
  intro i j
  rw [loopBulkSubstitution_iff_rowSum p e hp hfin u hu]
  intro d m
  rw [hc M₂ i j d m]
  have hrow : ∀ l : J,
      ((M₂ l j).coeff d).coeff m =
        ∑ t ∈ (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d m).toFinset,
          HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
            (((NovikovSeries.single t.1 1 *
                (List.map (fun r => u r ^ t.2 r) (t.2.support.sort)).prod).coeff d).coeff m) *
          ((M₁ l j).coeff t.1).coeff t.2 :=
    fun l => (loopBulkSubstitution_iff_rowSum p e hp hfin u hu (M₁ l j) (M₂ l j)).mp (hsub l j) d m
  trans (∑ l : J, ∑ t ∈ (novikovSuper_monomials_finite (par := p) (energy := e) hp hfin u hu d m).toFinset,
      ((C i l).coeff 0).coeff 0 *
        (HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
            (((NovikovSeries.single t.1 1 *
                (List.map (fun r => u r ^ t.2 r) (t.2.support.sort)).prod).coeff d).coeff m) *
          ((M₁ l j).coeff t.1).coeff t.2))
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrow l, Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hc M₁ i j t.1 t.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm]

end HodgeAtoms
