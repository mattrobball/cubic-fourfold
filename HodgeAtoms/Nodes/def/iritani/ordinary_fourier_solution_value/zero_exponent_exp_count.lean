module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- The product of shifted scalar series with a commuting basis is the product of the basis and
the scalar product. -/
theorem powerSeries_prod_r_coeff
    {H I : Type*} [Ring H] [Algebra ℂ H]
    (z : I → H) (x : I → PowerSeries ℂ) (l : List I) (S : ℕ) :
    PowerSeries.coeff S
      ((l.map (fun i =>
        PowerSeries.C (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
          PowerSeries.map ((LaurentPolynomial.C).comp (algebraMap ℂ H)) (x i))).prod)
    = (LaurentPolynomial.C ((l.map z).prod) *
        LaurentPolynomial.T (-(l.length : ℤ))) *
      LaurentPolynomial.C
        (algebraMap ℂ H (PowerSeries.coeff S ((l.map x).prod))) := by
  classical
  let φ : ℂ →+* LaurentPolynomial H :=
    (LaurentPolynomial.C).comp (algebraMap ℂ H)
  let B : I → LaurentPolynomial H := fun i =>
    LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)
  let r : I → PowerSeries (LaurentPolynomial H) := fun i =>
    PowerSeries.C (B i) * PowerSeries.map φ (x i)
  have hcomm_mk : ∀ {a b : ℕ → LaurentPolynomial H},
      (∀ i j, Commute (a i) (b j)) →
      Commute (PowerSeries.mk a) (PowerSeries.mk b) := by
    intro a b h
    change PowerSeries.mk a * PowerSeries.mk b = PowerSeries.mk b * PowerSeries.mk a
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr (s₁ := Finset.HasAntidiagonal.antidiagonal n)
      (s₂ := Finset.HasAntidiagonal.antidiagonal n)
      (M := LaurentPolynomial H) rfl fun p hp => ?_
    simp only [PowerSeries.coeff_mk, Prod.fst_swap, Prod.snd_swap]
    exact (h p.2 p.1).eq
  have hswap : ∀ (A M B N : PowerSeries (LaurentPolynomial H)),
      Commute B M → (A * M) * (B * N) = (A * B) * (M * N) := by
    intro A M B N hBM
    calc
      (A * M) * (B * N) = A * (M * (B * N)) := by rw [mul_assoc]
      _ = A * ((M * B) * N) := by rw [mul_assoc]
      _ = A * ((B * M) * N) := by rw [hBM.symm.eq]
      _ = A * (B * (M * N)) := by rw [mul_assoc]
      _ = (A * B) * (M * N) := by rw [← mul_assoc]
  have hswapL : ∀ (A M B N : LaurentPolynomial H),
      Commute B M → (A * M) * (B * N) = (A * B) * (M * N) := by
    intro A M B N hBM
    calc
      (A * M) * (B * N) = A * (M * (B * N)) := by rw [mul_assoc]
      _ = A * ((M * B) * N) := by rw [mul_assoc]
      _ = A * ((B * M) * N) := by rw [hBM.symm.eq]
      _ = A * (B * (M * N)) := by rw [mul_assoc]
      _ = (A * B) * (M * N) := by rw [← mul_assoc]
  have hCmk : ∀ a : LaurentPolynomial H,
      PowerSeries.C a = PowerSeries.mk (fun k => if k = 0 then a else 0) := by
    intro a
    ext k
    simp [PowerSeries.coeff_C]
  have hmapmk : ∀ f : PowerSeries ℂ,
      PowerSeries.map φ f =
        PowerSeries.mk (fun k => φ (PowerSeries.coeff k f)) := by
    intro f
    ext k
    simp [PowerSeries.coeff_map]
  have hcentral : ∀ c : ℂ, ∀ y : LaurentPolynomial H, Commute y (φ c) := by
    intro c y
    have hφ : φ c = algebraMap ℂ (LaurentPolynomial H) c := by
      rw [show φ c = LaurentPolynomial.C (algebraMap ℂ H c) from rfl,
        LaurentPolynomial.algebraMap_apply]
    rw [hφ]
    exact (Algebra.commutes c y).symm
  have hcomm_C_map : ∀ (a : LaurentPolynomial H) (f : PowerSeries ℂ),
      Commute (PowerSeries.C a) (PowerSeries.map φ f) := by
    intro a f
    rw [hCmk a, hmapmk f]
    refine hcomm_mk ?_
    intro i j
    by_cases hi : i = 0
    · subst hi
      simpa using hcentral (PowerSeries.coeff j f) a
    · simp [hi]
  have hprod :
      (l.map r).prod =
        PowerSeries.C ((l.map B).prod) * PowerSeries.map φ ((l.map x).prod) := by
    induction l with
    | nil => simp [r]
    | cons i l ih =>
        simp only [List.map_cons, List.prod_cons]
        change (PowerSeries.C (B i) * PowerSeries.map φ (x i)) *
            (l.map (fun i => PowerSeries.C (B i) * PowerSeries.map φ (x i))).prod =
          PowerSeries.C (B i * (l.map B).prod) *
            PowerSeries.map φ (x i * (l.map x).prod)
        rw [ih]
        have hC : PowerSeries.C (B i * (l.map B).prod) =
            PowerSeries.C (B i) * PowerSeries.C ((l.map B).prod) :=
          map_mul (PowerSeries.C (R := LaurentPolynomial H)) (B i) ((l.map B).prod)
        have hM : PowerSeries.map φ (x i * (l.map x).prod) =
            PowerSeries.map φ (x i) * PowerSeries.map φ ((l.map x).prod) :=
          map_mul (PowerSeries.map φ) (x i) ((l.map x).prod)
        rw [hC, hM]
        exact hswap (PowerSeries.C (B i)) (PowerSeries.map φ (x i))
          (PowerSeries.C ((l.map B).prod)) (PowerSeries.map φ ((l.map x).prod))
          (hcomm_C_map ((l.map B).prod) (x i))
  have hBprod_aux : ∀ (l : List I),
      (l.map B).prod =
        LaurentPolynomial.C ((l.map z).prod) *
          LaurentPolynomial.T (-(l.length : ℤ)) := by
    intro l
    induction l with
    | nil => simp [B]
    | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        change (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
            (l.map B).prod =
          LaurentPolynomial.C (z i * (l.map z).prod) *
            LaurentPolynomial.T (-(((l.length + 1 : ℕ) : ℤ)))
        rw [ih]
        have hBM : Commute (LaurentPolynomial.C ((l.map z).prod))
            (LaurentPolynomial.T (-1)) :=
          (LaurentPolynomial.commute_T (-1) (LaurentPolynomial.C ((l.map z).prod))).symm
        have hstep := hswapL (LaurentPolynomial.C (z i)) (LaurentPolynomial.T (-1))
          (LaurentPolynomial.C ((l.map z).prod))
          (LaurentPolynomial.T (-(l.length : ℤ))) hBM
        rw [hstep]
        have hC : LaurentPolynomial.C (z i) *
            LaurentPolynomial.C ((l.map z).prod) =
            LaurentPolynomial.C (z i * (l.map z).prod) := by
          rw [map_mul]
        have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial H) *
            (LaurentPolynomial.T (-(l.length : ℤ)) : LaurentPolynomial H) =
            (LaurentPolynomial.T (-1 + -(l.length : ℤ)) : LaurentPolynomial H) := by
          rw [← LaurentPolynomial.T_add]
        rw [hC, hT]
        have hexp : (-1 + -(l.length : ℤ)) = -(((l.length + 1 : ℕ) : ℤ)) := by
          push_cast
          ring
        rw [hexp]
  rw [show (l.map fun i =>
      PowerSeries.C (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
        PowerSeries.map ((LaurentPolynomial.C).comp (algebraMap ℂ H)) (x i)) =
      l.map r from rfl]
  have hBprod := hBprod_aux l
  rw [hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, hBprod]
  rfl

end HodgeAtoms
