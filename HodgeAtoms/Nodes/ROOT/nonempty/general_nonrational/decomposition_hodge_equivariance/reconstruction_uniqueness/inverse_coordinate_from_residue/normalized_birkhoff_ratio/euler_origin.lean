module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- At the origin an intertwiner of two Euler directions commutes with the constant matrices. -/
theorem eulerEquation_origin_commute
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    (H H' : Matrix K K (LaurentSeries (LaurentPolynomial ℂ)))
    (Θ C C' : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let const (A : Matrix K K (LaurentSeries (LaurentPolynomial ℂ))) : Matrix K K R :=
      Matrix.of fun i j => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (A i j))
    (∀ i j, ((C i j).coeff 0).coeff 0 = 0) → (∀ i j, ((C' i j).coeff 0).coeff 0 = 0) →
    (∀ i j k z, coef ((Θ * (const H' + C') - (const H + C) * Θ) i j) 0 0 k z = 0) →
    const H * Θ.map origin = Θ.map origin * const H' := by
  intro R coef origin const hC hC' h
  have ho := origin_ringHom_matrix (A := LaurentSeries (LaurentPolynomial ℂ)) (K := K) p e hp
  let emb (x : LaurentSeries (LaurentPolynomial ℂ)) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ x)
  have hzero (E : Matrix K K R) (hE : ∀ i j, ((E i j).coeff 0).coeff 0 = 0) (A) :
      (const A + E).map origin = const A := by
    refine Matrix.ext fun i j => ?_
    have hx : ((const A i j + E i j).coeff 0).coeff 0 = A i j := by
      rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add, hE, add_zero]
      show (((TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _ (A i j)) : R).coeff
        0).coeff 0) = _
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
    exact congrArg emb hx
  have h1 : (Θ * (const H' + C')).map origin = ((const H + C) * Θ).map origin := by
    refine Matrix.ext fun i j => congrArg emb ?_
    refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
    have hh := h i j k z
    have hs : coef ((Θ * (const H' + C')) i j - ((const H + C) * Θ) i j) 0 0 k z = 0 := hh
    have hs' : (((((Θ * (const H' + C')) i j).coeff 0).coeff 0 -
        ((((const H + C) * Θ) i j).coeff 0).coeff 0).coeff k).coeff z = 0 := by
      rw [← TauCeti.SuperMvPowerSeries.coeff_sub, ← TauCeti.NovikovSeries.coeff_sub]
      exact hs
    rw [HahnSeries.coeff_sub] at hs'
    exact sub_eq_zero.mp hs'
  rw [ho.2.1, ho.2.1, hzero C' hC', hzero C hC] at h1
  exact h1.symm

end HodgeAtoms
