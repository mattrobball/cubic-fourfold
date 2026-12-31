module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_series_homogeneous_mul

public noncomputable section

open TauCeti
namespace HodgeAtoms

local notation "𝒮(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- A homogeneous invertible loop matrix has homogeneous inverse with source and
target weights exchanged. Project its inverse onto the required weight in each entry.
Multiplication by the original matrix carries the omitted part off the identity weight. -/
theorem loopSeries_homogeneous_matrix_inverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (gr : D →+ ℤ) (du wz : ℤ) (wK : K → ℤ)
    {s t : K → ℤ} (A : Matrix K K 𝒮(p,e)) (hu : IsUnit A)
    (hA : ∀ i j d m k z,
      ((((A i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = s j - t i) :
    ∀ i j d m k z, ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = t j - s i := by
  classical
  let R := 𝒮(p,e)
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let S := SuperMvPowerSeries p (AlgHom.id L L)
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * wK j
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let w (d : D) (m : K →₀ ℕ) (k z : ℤ) := gr d + du * k + bulk m + wz * z
  let cz (z : ℤ) : LaurentPolynomial ℂ →+ ℂ :=
    { toFun := fun x => x.coeff z
      map_zero' := rfl
      map_add' := fun x y => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  let ck (k z : ℤ) : L →+ ℂ :=
    { toFun := fun x => cz z (x.coeff k)
      map_zero' := rfl
      map_add' := fun x y => by rw [HahnSeries.coeff_add, map_add] }
  let cm (m : K →₀ ℕ) (k z : ℤ) : S →+ ℂ :=
    { toFun := fun x => ck k z (x.coeff m)
      map_zero' := rfl
      map_add' := fun x y => by rw [SuperMvPowerSeries.coeff_add, map_add] }
  let c (d : D) (m : K →₀ ℕ) (k z : ℤ) : R →+ ℂ :=
    { toFun := fun x => cm m k z (x.coeff d)
      map_zero' := by rw [NovikovSeries.coeff_zero, map_zero]
      map_add' := fun x y => by rw [NovikovSeries.coeff_add, map_add] }
  let B := Ring.inverse A
  let cut (δ : ℤ) (x : R) (d : D) (m : K →₀ ℕ) : L :=
    { coeff := fun k => AddMonoidAlgebra.ofCoeff
        ((((x.coeff d).coeff m).coeff k).coeff.filter (fun z => w d m k z = δ))
      isPWO_support' := ((x.coeff d).coeff m).isPWO_support'.mono fun k hk h0 =>
        hk (by simp [h0, Finsupp.filter_zero]) }
  have cut_zero (δ : ℤ) (x : R) (d : D) (m : K →₀ ℕ)
      (hx : (x.coeff d).coeff m = 0) : cut δ x d m = 0 := by
    apply HahnSeries.ext
    funext k
    simp [cut, hx, Finsupp.filter_zero]
  let proj (δ : ℤ) (x : R) : R :=
    { coeff := fun d =>
        { coeff := cut δ x d
          coeff_eq_zero_of_not_oddSquarefree := fun hm =>
            cut_zero δ x d _ ((x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm) }
      finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
        ⟨fun hx => hd.1 (SuperMvPowerSeries.ext (funext fun m =>
          cut_zero δ x d m (by rw [hx, SuperMvPowerSeries.coeff_zero]))), hd.2⟩ }
  let P : Matrix K K R := Matrix.of fun i j => proj (t j - s i) (B i j)
  have hP (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      c d m k z (P i j) = if w d m k z = t j - s i then c d m k z (B i j) else 0 := by
    change ((((B i j).coeff d).coeff m).coeff k).coeff.filter
      (fun l => w d m k l = t j - s i) z = _
    rw [Finsupp.filter_apply]
    rfl
  have hgood : ∀ i j d m k z, c d m k z (P i j) ≠ 0 → w d m k z = t j - s i := by
    intro i j d m k z hn
    exact of_not_not fun h => hn ((hP i j d m k z).trans (ite_eq_right h))
  have hAP := loopSeries_homogeneous_matrix_mul p e gr du wz wK
    (sX := s) (tX := t) (sY := t) (tY := s) rfl A P hA hgood
  have hbad (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ)
      (hw : w d m k z = t j - t i) : c d m k z ((A * (B - P)) i j) = 0 := by
    rw [Matrix.mul_apply, map_sum]
    apply Finset.sum_eq_zero
    intro l _
    let x := A i l
    let y := (B - P) l j
    change cm m k z ((x * y).coeff d) = 0
    rw [NovikovSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hd : q.1 + q.2 = d := ((Set.Finite.mem_toFinset _).mp hq).1
    change ck k z (((x.coeff q.1) * (y.coeff q.2)).coeff m) = 0
    by_cases hm : OddSquarefree p m
    · rw [superCoeff_mul _ _ hm, map_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hsum : r.1 + r.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      have hprod : ck k z ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2) = 0 := by
        change cz z (((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2).coeff k) = 0
        rw [HahnSeries.coeff_mul, map_sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hk : a.1 + a.2 = k := (Finset.mem_antidiagonal.mp ha).2.2
        by_contra hn
        obtain ⟨b, hb, b', hb', hz⟩ := Finset.mem_add.1
          (AddMonoidAlgebra.support_coeff_mul_subset
            (((x.coeff q.1).coeff r.1).coeff a.1) (((y.coeff q.2).coeff r.2).coeff a.2)
            (Finsupp.mem_support_iff.2 hn))
        have hx : w q.1 r.1 a.1 b = s l - t i :=
          hA i l _ _ _ _ (Finsupp.mem_support_iff.1 hb)
        have hy : w q.2 r.2 a.2 b' = t j - s l := by
          dsimp only [w] at hx hw ⊢
          rw [← hd, ← hsum, ← hk, ← hz, map_add, map_add, mul_add, mul_add] at hw
          omega
        have hzero : c q.2 r.2 a.2 b' ((B - P) l j) = 0 := by
          rw [Matrix.sub_apply, map_sub, hP, ite_eq_left hy, sub_self]
        exact Finsupp.mem_support_iff.1 hb' hzero
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) with h | h
      · rw [h, one_smul, hprod]
      · rw [h, Units.neg_smul, one_smul, map_neg, hprod, neg_zero]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, map_zero]
  have hright : A * P = 1 := by
    apply loopMatrix_ext p e
    intro i j d m k z
    change c d m k z ((A * P) i j) = c d m k z ((1 : Matrix K K R) i j)
    by_cases hw : w d m k z = t j - t i
    · have h := hbad i j d m k z hw
      rw [mul_sub, show A * B = 1 from Ring.mul_inverse_cancel A hu, Matrix.sub_apply,
        map_sub, sub_eq_zero] at h
      exact h.symm
    · rw [show c d m k z ((A * P) i j) = 0 from
        Classical.byContradiction fun hn => hw (hAP i j d m k z hn), Matrix.one_apply]
      split_ifs with hij
      · subst j
        have hc := loopConstant_coeff p e 1 d m k z
        rw [map_one, map_one, map_one, NovikovSeries.single_zero_one] at hc
        symm
        exact hc.trans (ite_eq_right (by
          rintro ⟨rfl, rfl, rfl, rfl⟩
          exact hw (by simp [w])))
      · rw [map_zero]
  have heq : B = P := by
    change Ring.inverse A = P
    calc
      _ = Ring.inverse A * (A * P) := by rw [hright, mul_one]
      _ = P := Ring.inverse_mul_cancel_left A P hu
  intro i j d m k z hn
  exact hgood i j d m k z (heq ▸ (show c d m k z (B i j) ≠ 0 from hn))

end HodgeAtoms
