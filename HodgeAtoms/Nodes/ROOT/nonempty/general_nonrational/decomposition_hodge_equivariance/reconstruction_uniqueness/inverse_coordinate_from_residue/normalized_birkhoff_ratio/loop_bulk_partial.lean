module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open TauCeti
open scoped BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- There is a family of additive endomorphisms of the loop-valued Novikov super series ring
whose coefficients are the right partial derivatives in the bulk variables, and which commutes
with extracting loop coefficients. -/
theorem exists_loopBulkPartial
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    ∃ bulkDeriv : K → 𝒮(p,e,A∞) →+ 𝒮(p,e,A∞),
      ∀ (a : K) (x : 𝒮(p,e,A∞)),
        (∀ d : D, (bulkDeriv a x).coeff d =
          TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d)) ∧
        ∀ (z : ℤ) (d : D), (loopCoeffHom p e z (bulkDeriv a x)).coeff d =
          TauCeti.SuperMvPowerSeries.pderiv p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a
            ((loopCoeffHom p e z x).coeff d) := by
  classical
  let pbeOp : ∀ {A : Type} [CommRing A], K → 𝒮(p,e,A) →+ 𝒮(p,e,A) :=
    fun {A} _ a =>
      { toFun := fun x =>
          { coeff := fun d =>
              TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d)
            finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
              ⟨fun hEq => hd.1 (by rw [hEq, map_zero]), hd.2⟩ }
        map_zero' := by
          apply TauCeti.NovikovSeries.ext
          intro d
          show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A A) a
            ((0 : 𝒮(p,e,A)).coeff d) = (0 : 𝒮(p,e,A)).coeff d
          rw [TauCeti.NovikovSeries.coeff_zero, map_zero]
        map_add' := by
          intro x y
          apply TauCeti.NovikovSeries.ext
          intro d
          show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A A) a ((x + y).coeff d) =
            TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d) +
              TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (y.coeff d)
          rw [TauCeti.NovikovSeries.coeff_add, map_add] }
  refine ⟨fun a => pbeOp (A := A∞) a, ?_⟩
  intro a x
  constructor
  · intro d
    rfl
  · intro z d
    have hpderiv : ∀ (y : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) (z : ℤ),
        loopCoeffHom p e z (pbeOp (A := A∞) a y) =
          pbeOp (A := LaurentSeries ℂ) a (loopCoeffHom p e z y) := by
      intro y z
      have hcastA : ∀ n : ℕ, (n : A∞) = HahnSeries.C (LaurentPolynomial.C (n : ℂ)) := by
        intro n; simp
      have hcastS : ∀ n : ℕ, (n : LaurentSeries ℂ) = HahnSeries.C (n : ℂ) := by
        intro n; simp
      have h1A : ∀ n : ℕ, (n : A∞) + 1 =
          HahnSeries.C (LaurentPolynomial.C ((n : ℂ) + 1)) := by
        intro n
        rw [hcastA]
        have e1 : (1 : A∞) = HahnSeries.C (1 : LaurentPolynomial ℂ) := by
          rw [← map_one (HahnSeries.C : LaurentPolynomial ℂ →+* A∞)]
        rw [e1, ← map_add (HahnSeries.C : LaurentPolynomial ℂ →+* A∞)]
        congr 1
        rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ),
          ← map_add (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)]
      have lp_units_coeff : ∀ (u : ℤˣ) (y : LaurentPolynomial ℂ) (z : ℤ),
          (u • y).coeff z = u • y.coeff z := by
        intro u y z
        rcases Int.units_eq_one_or u with h | h
        · rw [h, one_smul, one_smul]
        · rw [h]
          have h1 : (-1 : ℤˣ) • y = -y := by
            simp [Units.smul_def]
          have h2 : (-1 : ℤˣ) • y.coeff z = -(y.coeff z) := by
            simp [Units.smul_def]
          rw [h1, h2, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      have h2A : ∀ w : A∞, (((((m a : A∞) + 1) * ((-1 : ℤˣ) ^ TauCeti.koszulExponent p m
            (Finsupp.single a 1)) • w).coeff k).coeff z) =
          ((((m a : ℂ) + 1) * ((-1 : ℤˣ) ^ TauCeti.koszulExponent p m
            (Finsupp.single a 1)) • ((w.coeff k).coeff z))) := by
        intro w
        rw [h1A, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_smul]
        simp only [smul_eq_mul]
        rw [LaurentPolynomial.coeff_C_mul, lp_units_coeff]
      have h2S : ∀ w : LaurentSeries ℂ, (((((m a : LaurentSeries ℂ) + 1) *
            ((-1 : ℤˣ) ^ TauCeti.koszulExponent p m (Finsupp.single a 1)) • w).coeff k)) =
          (((m a : ℂ) + 1) * ((-1 : ℤˣ) ^ TauCeti.koszulExponent p m
            (Finsupp.single a 1)) • (w.coeff k)) := by
        intro w
        have h1S : (m a : LaurentSeries ℂ) + 1 = HahnSeries.C ((m a : ℂ) + 1) := by
          rw [hcastS]
          have e1 : (1 : LaurentSeries ℂ) = HahnSeries.C (1 : ℂ) := by
            rw [← map_one (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
          rw [e1, ← map_add (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
        rw [h1S, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
        congr 1
      rw [loopCoeffHom_coeff]
      show (((TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a
          (y.coeff d)).coeff m).coeff k).coeff z =
        ((TauCeti.SuperMvPowerSeries.pderiv p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a
          ((loopCoeffHom p e z y).coeff d)).coeff m).coeff k
      rw [TauCeti.SuperMvPowerSeries.coeff_pderiv,
        TauCeti.SuperMvPowerSeries.coeff_pderiv]
      have hcast := h2A ((y.coeff d).coeff (m + Finsupp.single a 1))
      have hcast' := h2S ((loopCoeffHom p e z y).coeff d |>.coeff (m + Finsupp.single a 1))
      rw [hcast, hcast']
      congr 1
      congr 1
      rw [loopCoeffHom_coeff]
    exact congrArg (fun s : 𝒮(p,e,LaurentSeries ℂ) => s.coeff d) (hpderiv x z)

end HodgeAtoms
