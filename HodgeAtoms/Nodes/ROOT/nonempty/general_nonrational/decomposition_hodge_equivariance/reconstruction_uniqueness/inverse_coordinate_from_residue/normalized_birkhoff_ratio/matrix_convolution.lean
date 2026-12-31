module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_convolution_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.product_coefficient

public noncomputable section
open TauCeti
open scoped Classical
namespace HodgeAtoms
set_option quotPrecheck false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id ℙ ℙ)) _ e

/-- Signed Fourier convolution in left coordinates agrees with matrix
multiplication in right coordinates, including a common column scalar. -/
theorem rpow_matrix_convolution
    {J L : Type} [LinearOrder J] [Fintype J] [AddCommGroup L]
    (p : J → ZMod 2) (D : AddSubmonoid L) (e : D →+ ℝ)
    (θ : J → ℤ) (hp : ∀ a, Odd (θ a) ↔ p a = 1) (δ : J → ℕ)
    (X Y : Matrix J J 𝒮(p,e))
    (hy : ∀ i j d m, ((Y i j).coeff d).coeff m =
      PowerSeries.C (PowerSeries.coeff 0 (((Y i j).coeff d).coeff m)))
    (i j : J) (d : D) (m : J →₀ ℕ) (k : ℤ) (n : ℕ) (hm : OddSquarefree p m)
    (c : ℂ) :
    let get (a : 𝒮(p,e)) (t : ℕ) (l : L × ℤ) (u : J →₀ ℕ) : ℂ :=
      if h : l.1 ∈ D then (PowerSeries.coeff t ((a.coeff ⟨l.1,h⟩).coeff u)).coeff l.2 else 0
    let left (a : 𝒮(p,e)) (t : ℕ) (l : L × ℤ) (u : J →₀ ℕ) (r : J) :=
      (-1 : ℂ) ^ (oddDegree p u * δ r) * get a t l u
    let sign (u : J →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ a, Odd (θ a) → m a ≤ 1 then
      bulkKoszulSign θ (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    (∀ r l u, get (X i r) n l u ≠ 0 → (oddDegree p u : ZMod 2) = δ i + (δ r : ZMod 2)) →
    (∑ᶠ s : (L × ℤ) × (J →₀ ℕ), (sign s.2 : ℂ) * ∑ r,
      (c * left (Y r j) 0 s.1 s.2 r) * left (X i r) n ((d.val,k) - s.1) (m - s.2) i) =
      c * left ((X * Y) i j) n (d.val,k) m i := by
  intro get left sign hpar
  let t (r : J) (s : (L × ℤ) × (J →₀ ℕ)) := if s.2 ≤ m then
      (-1 : ℂ) ^ koszulExponent p (m-s.2) s.2 *
        (get (X i r) n ((d.1,k)-s.1) (m-s.2) * get (Y r j) 0 s.1 s.2) else 0
  have hprod (r : J) : Function.HasFiniteSupport (t r) ∧
      (PowerSeries.coeff n ((((X i r * Y r j).coeff d)).coeff m)).coeff k = ∑ᶠ s, t r s :=
    rpow_product_coefficient p D e (X i r) (Y r j) (hy r j) d m k n hm
  let coef : 𝒮(p,e) →+ ℂ :=
    { toFun := fun x => (PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, map_add, HahnSeries.coeff_add] }
  have hsum : get ((X * Y) i j) n (d.val,k) m = ∑ᶠ s, ∑ r, t r s := by
    simp only [get, dif_pos d.property]
    change coef ((X * Y) i j) = _
    rw [Matrix.mul_apply, map_sum, finsum_sum_comm _ _ (fun r _ => (hprod r).1)]
    exact Finset.sum_congr rfl fun r _ => (hprod r).2
  have hgood : ∀ a, Odd (θ a) → m a ≤ 1 :=
    fun a h => oddSquarefree_iff.mp hm a ((hp a).mp h)
  unfold left
  rw [hsum, mul_finsum, mul_finsum]
  refine finsum_congr fun s => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hu : s.2 ≤ m
  · by_cases hx : get (X i r) n ((d.val,k)-s.1) (m-s.2) = 0
    · simp [t, hx]
    have hsg := descendant_signed_convolution_factor p (m-s.2) s.2 (δ i) (δ r)
      (by rwa [tsub_add_cancel_of_le hu]) (hpar r _ _ hx)
    have hsign : (sign s.2 : ℂ) = (-1 : ℂ) ^ koszulExponent p s.2 (m-s.2) := by
      unfold sign
      rw [ite_eq_left ⟨hu,hgood⟩, bulkKoszulSign_sort_append,
        bulkCrossExp_eq_koszulExponent θ p hp, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hadd : oddDegree p m = oddDegree p (m-s.2) + oddDegree p s.2 := by
      rw [← map_add, tsub_add_cancel_of_le hu]
    rw [hsign, hadd, add_mul, pow_add]
    simp only [t, if_pos hu]
    calc
      _ = ((-1 : ℂ) ^ koszulExponent p s.2 (m-s.2) * (-1 : ℂ) ^ (oddDegree p s.2 * δ r)) *
          (c * (-1 : ℂ) ^ (oddDegree p (m-s.2) * δ i) *
          get (X i r) n ((d.val,k)-s.1) (m-s.2) * get (Y r j) 0 s.1 s.2) := by ac_rfl
      _ = _ := by rw [hsg]; ac_rfl
  · simp [sign, hu, t]

end HodgeAtoms
