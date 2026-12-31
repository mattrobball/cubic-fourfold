module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_left_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_convolution_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.unit_column

public noncomputable section
open TauCeti
open scoped Classical
namespace HodgeAtoms
set_option quotPrecheck false
local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id 𝕃 𝕃)) _ e

/-- A loop-constant left matrix of parity shift b acts by convolution.
The column sign of the intermediate basis vector becomes the final column sign. -/
theorem loop_left_matrix_convolution
    {J L : Type} [LinearOrder J] [Fintype J] [AddCommGroup L]
    (p : J → ZMod 2) (D : AddSubmonoid L) (e : D →+ ℝ)
    (θ : J → ℤ) (hp : ∀ a, Odd (θ a) ↔ p a = 1) (δ : J → ℕ)
    (X Y : Matrix J J 𝒮(p,e))
    (hx0 : ∀ i j d m k w, w ≠ 0 → ((((X i j).coeff d).coeff m).coeff k).coeff w = 0)
    (i j : J) (d : D) (m : J →₀ ℕ) (k : ℤ) (n : ℤ) (hm : OddSquarefree p m)
    (b : ℕ) :
    let c (r : J) := (-1 : ℂ) ^ (b * (δ r + 1))
    let get (a : 𝒮(p,e)) (t : ℤ) (l : L × ℤ) (u : J →₀ ℕ) : ℂ :=
      if h : l.1 ∈ D then ((((a.coeff ⟨l.1,h⟩).coeff u).coeff l.2).coeff t) else 0
    let left (a : 𝒮(p,e)) (t : ℤ) (l : L × ℤ) (u : J →₀ ℕ) (r : J) :=
      (-1 : ℂ) ^ (oddDegree p u * δ r) * get a t l u
    let sign (u : J →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ a, Odd (θ a) → m a ≤ 1 then
      bulkKoszulSign θ (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    (∀ r l u, get (X i r) 0 l u ≠ 0 → (oddDegree p u : ZMod 2) = δ i + ((δ r + b : ℕ) : ZMod 2)) →
    (∀ r l u, get (Y r j) n l u ≠ 0 → (oddDegree p u : ZMod 2) = δ r + (δ j : ZMod 2)) →
    (∑ᶠ s : (L × ℤ) × (J →₀ ℕ), (sign s.2 : ℂ) * ∑ r,
      (c r * left (Y r j) n s.1 s.2 r) * left (X i r) 0 ((d.val,k) - s.1) (m - s.2) i) =
      c j * left ((X * Y) i j) n (d.val,k) m i := by
  intro c get left sign hpar hY
  let t (r : J) (s : (L × ℤ) × (J →₀ ℕ)) := if s.2 ≤ m then
      (-1 : ℂ) ^ koszulExponent p (m-s.2) s.2 *
        (get (X i r) 0 ((d.1,k)-s.1) (m-s.2) * get (Y r j) n s.1 s.2) else 0
  have hprod (r : J) : Function.HasFiniteSupport (t r) ∧
      (((((X i r * Y r j).coeff d).coeff m).coeff k).coeff n) = ∑ᶠ s, t r s := by
    have h := descendantLoop_left_product_coefficient p D e (X i r) (Y r j) (hx0 i r) d m k (n - 1) hm
    simp only [sub_add_cancel] at h
    exact h
  let coef : 𝒮(p,e) →+ ℂ :=
    { toFun := fun x => ((((x.coeff d).coeff m).coeff k).coeff n)
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
          HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]
        rfl }
  have hsum : get ((X * Y) i j) n (d.val,k) m = ∑ᶠ s, ∑ r, t r s := by
    simp only [get, dite_eq_left d.property]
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
  · by_cases hx : get (X i r) 0 ((d.val,k)-s.1) (m-s.2) = 0
    · simp [t, hx]
    by_cases hy : get (Y r j) n s.1 s.2 = 0
    · simp [t, hy]
    have hc : c r = c j * (-1 : ℂ) ^ (oddDegree p s.2 * b) := by
      unfold c
      rw [← pow_add]
      apply neg_one_pow_eq_of_modEq_two
      apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
      have htwo (x : ZMod 2) : x + x = 0 := by
        rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hY r _ _ hy]
      rw [mul_comm (_ + _) (b : ZMod 2), ← mul_add]
      congr 1
      calc
        _ = (δ r : ZMod 2) + 1 + (δ j + (δ j : ZMod 2)) := by rw [htwo, add_zero]
        _ = _ := by simp only [add_assoc, add_comm, add_left_comm]
    have hsg := descendant_signed_convolution_factor p (m-s.2) s.2 (δ i) (δ r + b)
      (by rwa [tsub_add_cancel_of_le hu]) (hpar r _ _ hx)
    have hsign : (sign s.2 : ℂ) = (-1 : ℂ) ^ koszulExponent p s.2 (m-s.2) := by
      unfold sign
      rw [ite_eq_left ⟨hu,hgood⟩, bulkKoszulSign_sort_append,
        bulkCrossExp_eq_koszulExponent θ p hp, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hadd : oddDegree p m = oddDegree p (m-s.2) + oddDegree p s.2 := by
      rw [← map_add, tsub_add_cancel_of_le hu]
    rw [hsign, hadd, add_mul, pow_add, hc]
    rw [mul_add, pow_add] at hsg
    simp only [t, ite_eq_left hu]
    calc
      _ = ((-1 : ℂ) ^ koszulExponent p s.2 (m-s.2) *
          ((-1 : ℂ) ^ (oddDegree p s.2 * δ r) * (-1 : ℂ) ^ (oddDegree p s.2 * b))) *
          (c j * (-1 : ℂ) ^ (oddDegree p (m-s.2) * δ i) *
          get (X i r) 0 ((d.val,k)-s.1) (m-s.2) * get (Y r j) n s.1 s.2) := by ac_rfl
      _ = _ := by rw [hsg]; ac_rfl
  · simp [sign, hu, t]

end HodgeAtoms
