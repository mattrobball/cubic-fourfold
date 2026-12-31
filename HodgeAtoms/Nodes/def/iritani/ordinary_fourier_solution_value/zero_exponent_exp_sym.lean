module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp_count
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- Expanding a power of a sum of commuting shifted scalar series in the ring of power series
and extracting its coefficient yields the symmetric-power sum with multinomial weights. -/
theorem powerSeries_coeff_pow_sum_r
    {H I : Type*} [Ring H] [Algebra ℂ H] [Fintype I] [DecidableEq I] [LinearOrder I]
    (z : I → H) (hz : ∀ i j, Commute (z i) (z j))
    (x : I → PowerSeries ℂ) (a S : ℕ) :
    PowerSeries.coeff S
      ((∑ i, PowerSeries.C (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
        PowerSeries.map ((LaurentPolynomial.C).comp (algebraMap ℂ H)) (x i)) ^ a)
    = ∑ m : (Finset.univ : Finset I).sym a,
        (Multiset.countPerms m.val.val : ℕ) •
          ((LaurentPolynomial.C ((m.val.val.sort (· ≤ ·)).map z).prod *
            LaurentPolynomial.T (-(a : ℤ))) *
            LaurentPolynomial.C (algebraMap ℂ H
              (PowerSeries.coeff S ((m.val.val.sort (· ≤ ·)).map x).prod))) := by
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
  have hcomm_map_map : ∀ (f g : PowerSeries ℂ),
      Commute (PowerSeries.map φ f) (PowerSeries.map φ g) := by
    intro f g
    rw [hmapmk f, hmapmk g]
    refine hcomm_mk ?_
    intro i j
    exact hcentral (PowerSeries.coeff j g) (φ (PowerSeries.coeff i f))
  have hCz : ∀ i j : I,
      Commute (LaurentPolynomial.C (z i)) (LaurentPolynomial.C (z j)) := by
    intro i j
    show LaurentPolynomial.C (z i) * LaurentPolynomial.C (z j) =
      LaurentPolynomial.C (z j) * LaurentPolynomial.C (z i)
    rw [← map_mul, (hz i j).eq, map_mul]
  have hBcomm : ∀ i j : I, Commute (B i) (B j) := by
    intro i j
    have hTj : Commute (LaurentPolynomial.C (z j))
        (LaurentPolynomial.T (-1)) :=
      (LaurentPolynomial.commute_T (-1) (LaurentPolynomial.C (z j))).symm
    have hTi : Commute (LaurentPolynomial.C (z i))
        (LaurentPolynomial.T (-1)) :=
      (LaurentPolynomial.commute_T (-1) (LaurentPolynomial.C (z i))).symm
    show (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
        (LaurentPolynomial.C (z j) * LaurentPolynomial.T (-1)) =
      (LaurentPolynomial.C (z j) * LaurentPolynomial.T (-1)) *
        (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1))
    rw [hswapL (LaurentPolynomial.C (z i)) (LaurentPolynomial.T (-1))
        (LaurentPolynomial.C (z j)) (LaurentPolynomial.T (-1)) hTj,
      hswapL (LaurentPolynomial.C (z j)) (LaurentPolynomial.T (-1))
        (LaurentPolynomial.C (z i)) (LaurentPolynomial.T (-1)) hTi]
    rw [(hCz i j).eq]
  have hr : ∀ i j : I, Commute (r i) (r j) := by
    intro i j
    have hMmap : Commute (PowerSeries.map φ (x i)) (PowerSeries.map φ (x j)) :=
      hcomm_map_map (x i) (x j)
    have hjc : Commute (PowerSeries.C (B j)) (PowerSeries.map φ (x i)) :=
      hcomm_C_map (B j) (x i)
    have hic : Commute (PowerSeries.C (B i)) (PowerSeries.map φ (x j)) :=
      hcomm_C_map (B i) (x j)
    have hCB : Commute (PowerSeries.C (B i)) (PowerSeries.C (B j)) := by
      show PowerSeries.C (B i) * PowerSeries.C (B j) =
        PowerSeries.C (B j) * PowerSeries.C (B i)
      rw [← map_mul, (hBcomm i j).eq, map_mul]
    show (PowerSeries.C (B i) * PowerSeries.map φ (x i)) *
        (PowerSeries.C (B j) * PowerSeries.map φ (x j)) =
      (PowerSeries.C (B j) * PowerSeries.map φ (x j)) *
        (PowerSeries.C (B i) * PowerSeries.map φ (x i))
    rw [hswap (PowerSeries.C (B i)) (PowerSeries.map φ (x i))
        (PowerSeries.C (B j)) (PowerSeries.map φ (x j)) hjc,
      hswap (PowerSeries.C (B j)) (PowerSeries.map φ (x j))
        (PowerSeries.C (B i)) (PowerSeries.map φ (x i)) hic]
    rw [hCB.eq, hMmap.eq]
  have hpair : (((Finset.univ : Finset I) : Set I)).Pairwise
      (fun i j => Commute (r i) (r j)) := by
    intro i _ j _ hij
    exact hr i j
  rw [show (∑ i, PowerSeries.C (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-1)) *
      PowerSeries.map ((LaurentPolynomial.C).comp (algebraMap ℂ H)) (x i)) =
      ∑ i, r i from rfl]
  rw [Finset.sum_pow_of_commute r Finset.univ hpair a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcast : (Multiset.countPerms m.val.val : PowerSeries (LaurentPolynomial H)) =
      PowerSeries.C (Multiset.countPerms m.val.val : LaurentPolynomial H) :=
    (map_natCast (PowerSeries.C : LaurentPolynomial H →+* PowerSeries (LaurentPolynomial H))
      (Multiset.countPerms m.val.val)).symm
  rw [hcast, PowerSeries.coeff_C_mul, ← nsmul_eq_mul]
  congr 1
  let l : List I := m.val.val.sort (· ≤ ·)
  have hlen : l.length = a := by
    dsimp only [l]
    rw [Multiset.length_sort]
    exact m.val.property
  have hnoncomm : (m.val.val.map r).noncommProd
      (Multiset.map_set_pairwise (fun i _ j _ _ => hr i j)) = (l.map r).prod := by
    have hcoe : ((l.map r : List _) : Multiset (PowerSeries (LaurentPolynomial H))) =
        m.val.val.map r := by
      dsimp only [l]
      rw [← Multiset.map_coe, Multiset.sort_eq]
    have h1 := Multiset.noncommProd.congr_simp (m.val.val.map r)
      ((l.map r : List _) : Multiset (PowerSeries (LaurentPolynomial H))) hcoe.symm
      (Multiset.map_set_pairwise (fun i _ j _ _ => hr i j))
    rw [h1, Multiset.noncommProd_coe]
  rw [hnoncomm]
  have hprod := powerSeries_prod_r_coeff z x l S
  rw [hprod]
  have hlen' : (m.val.val.sort (· ≤ ·)).length = a := hlen
  rw [hlen']

end HodgeAtoms
