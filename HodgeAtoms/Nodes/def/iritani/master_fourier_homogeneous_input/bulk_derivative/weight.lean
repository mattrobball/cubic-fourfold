module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.algebra
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.algebra.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic

public section

namespace HodgeAtoms

/-- If `p` has weight `w` and the bulk-product input `q i` has weight `degree i + 2 - theta a`,
then `bulkDerivativeInput theta a q p` has weight `w + 2 - theta a`. -/
theorem fourierPositiveInputWeight_bulkDerivativeInput
    {D I J : Type} [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (curve : D → ℤ) (hcurve : ∀ x y, curve (x + y) = curve x + curve y)
    (theta : J → ℤ) (degree : I → ℕ) (a : J)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hq : ∀ i, FourierPositiveInputWeight curve theta degree (degree i + 2 - theta a) (q i))
    (w : ℤ) (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hp : FourierPositiveInputWeight curve theta degree w p) :
    FourierPositiveInputWeight curve theta degree (w + 2 - theta a)
      (bulkDerivativeInput theta a q p) := by
  classical
  rw [fourierPositiveInputWeight_iff]
  constructor
  · intro d m hbad
    rw [bulkDerivativeInput_apply, ite_eq_left hbad]
  · intro d m a0 z k hcoef
    obtain ⟨_, hpw⟩ := (fourierPositiveInputWeight_iff curve theta degree w p).mp hp
    have hqw : ∀ (i : I) (d : D) (m : J →₀ ℕ) (a0 : I) (z k : ℕ),
        ((q i d m (a0, z)).coeff k) ≠ 0 →
        curve d + m.sum (fun j e => (e : ℤ) * theta j) + degree a0 + 2 * (z : ℤ) +
          2 * (k : ℤ) = (degree i : ℤ) + 2 - theta a := by
      intro i
      exact ((fourierPositiveInputWeight_iff curve theta degree
        (degree i + 2 - theta a) (q i)).mp (hq i)).2
    by_cases hbad : ∃ j, Odd (theta j) ∧ 1 < m j
    · rw [bulkDerivativeInput_apply, ite_eq_left hbad] at hcoef
      exact (hcoef (by simp)).elim
    · let cL : ℤ := fourierLeftBulkCoefficient
        (fun j => if Odd (theta j) then (1 : ℤ) else 0) a m
      let S1 : (I × ℕ) →₀ Polynomial ℂ :=
        ((p d (m + Finsupp.single a 1)).mapDomain
          (fun u : I × ℕ => (u.1, u.2 + 1))).mapRange
            (fun c' => (cL : Polynomial ℂ) * c') (mul_zero _)
      let F : (D × D) → ((J →₀ ℕ) × (J →₀ ℕ)) → (I × ℕ) →₀ Polynomial ℂ :=
        fun ds ns =>
          (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial ℂ) *
            ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial ℂ)) •
            ((p ds.1 ns.1).sum fun term c =>
              ((q term.1 ds.2 ns.2).mapRange (fun c' => c * c') (mul_zero c)).mapDomain
                (fun u : I × ℕ => (u.1, u.2 + term.2))))
      let S2 : (I × ℕ) →₀ Polynomial ℂ :=
        ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m, F ds ns
      have hS : bulkDerivativeInput theta a q p d m = S1 + S2 := by
        rw [bulkDerivativeInput_apply, ite_eq_right hbad]
      have hcoef_sum :
          ((bulkDerivativeInput theta a q p d m (a0, z)).coeff k) =
            ((S1 (a0, z)).coeff k) + ((S2 (a0, z)).coeff k) := by
        rw [hS, Finsupp.add_apply, Polynomial.coeff_add]
      have hmap_nonzero : ∀ (z1 : ℕ) (v : (I × ℕ) →₀ Polynomial ℂ),
          (((v.mapDomain (fun u : I × ℕ => (u.1, u.2 + z1))) (a0, z)).coeff k) ≠ 0 →
          ∃ z2 : ℕ, z = z2 + z1 ∧ ((v (a0, z2)).coeff k) ≠ 0 := by
        intro z1 v hv
        let f : I × ℕ → I × ℕ := fun u => (u.1, u.2 + z1)
        have hf_inj : Function.Injective f := by
          intro p1 p2 h
          dsimp only [f] at h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Nat.add_right_cancel h.2)
        change (((v.mapDomain f) (a0, z)).coeff k) ≠ 0 at hv
        have hne : v.mapDomain f (a0, z) ≠ 0 := by
          intro h0
          apply hv
          rw [h0]
          simp
        obtain ⟨u, hu⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (f := f) hne
        obtain ⟨a', z2⟩ := u
        dsimp only [f] at hu
        have hz : z2 + z1 = z := congrArg Prod.snd hu
        refine ⟨z2, hz.symm, ?_⟩
        have hv' : ((v.mapDomain f (f (a0, z2))).coeff k) ≠ 0 := by
          have hpt : f (a0, z2) = (a0, z) := by
            dsimp only [f]
            exact Prod.ext rfl hz
          rw [hpt]
          exact hv
        rw [Finsupp.mapDomain_apply_of_injective hf_inj v (a0, z2)] at hv'
        exact hv'
      by_cases hS1 : ((S1 (a0, z)).coeff k) ≠ 0
      · have hS1_val : ((S1 (a0, z)).coeff k) =
            (cL : ℂ) * ((((p d (m + Finsupp.single a 1)).mapDomain
              (fun u : I × ℕ => (u.1, u.2 + 1))) (a0, z)).coeff k) := by
          simp only [S1, Finsupp.mapRange_apply, Polynomial.coeff_intCast_mul]
        have hmapcoeff :
            ((((p d (m + Finsupp.single a 1)).mapDomain
              (fun u : I × ℕ => (u.1, u.2 + 1))) (a0, z)).coeff k) ≠ 0 := by
          intro h0
          exact hS1 (by rw [hS1_val, h0, mul_zero])
        obtain ⟨z', hz', hpnz⟩ := hmap_nonzero 1 (p d (m + Finsupp.single a 1)) hmapcoeff
        have hpeq := hpw d (m + Finsupp.single a 1) a0 z' k hpnz
        have hmadd : (m + Finsupp.single a 1).sum (fun j e => (e : ℤ) * theta j) =
            m.sum (fun j e => (e : ℤ) * theta j) + theta a := by
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
            Finsupp.sum_single_index (by simp)]
          simp
        have hzcast : (z : ℤ) = (z' : ℤ) + 1 := by
          rw [hz']
          push_cast
          ring
        rw [hmadd] at hpeq
        rw [hzcast]
        linarith
      · have hS10 : ((S1 (a0, z)).coeff k) = 0 := not_not.mp hS1
        have hS2 : ((S2 (a0, z)).coeff k) ≠ 0 := by
          intro h0
          exact hcoef (by rw [hcoef_sum, hS10, h0, zero_add])
        have hS2_coef :
            ((S2 (a0, z)).coeff k) =
              ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
                ((F ds ns (a0, z)).coeff k) := by
          dsimp only [S2]
          simp only [Finset.sum_apply', Polynomial.finsetSum_coeff]
        have hsum_ne : (∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
            ((F ds ns (a0, z)).coeff k)) ≠ 0 := by
          rw [← hS2_coef]
          exact hS2
        obtain ⟨ds, hds, hds_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        obtain ⟨ns, hns, hns_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hds_ne
        let S3 : (I × ℕ) →₀ Polynomial ℂ :=
          (p ds.1 ns.1).sum fun term c =>
            ((q term.1 ds.2 ns.2).mapRange (fun c' => c * c') (mul_zero c)).mapDomain
              (fun u : I × ℕ => (u.1, u.2 + term.2))
        have hF_coeff : ((F ds ns (a0, z)).coeff k) =
            ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 * bulkDerivSign theta a ns.1 : ℤ) : ℂ)) *
              ((S3 (a0, z)).coeff k) := by
          dsimp only [F, S3]
          rw [Finsupp.smul_apply, smul_eq_mul, ← Int.cast_mul, Polynomial.coeff_intCast_mul]
        have hS3 : ((S3 (a0, z)).coeff k) ≠ 0 := by
          intro h0
          exact hns_ne (by rw [hF_coeff, h0, mul_zero])
        have hS3_coeff :
            ((S3 (a0, z)).coeff k) =
              ∑ term ∈ (p ds.1 ns.1).support,
                ((((q term.1 ds.2 ns.2).mapRange (fun c' => p ds.1 ns.1 term * c')
                    (mul_zero _)).mapDomain
                  (fun u : I × ℕ => (u.1, u.2 + term.2))) (a0, z)).coeff k := by
          dsimp only [S3]
          rw [Finsupp.sum_apply, Finsupp.sum, Polynomial.finsetSum_coeff]
        have hsum_ne3 : (∑ term ∈ (p ds.1 ns.1).support,
            ((((q term.1 ds.2 ns.2).mapRange (fun c' => p ds.1 ns.1 term * c')
                (mul_zero _)).mapDomain
              (fun u : I × ℕ => (u.1, u.2 + term.2))) (a0, z)).coeff k) ≠ 0 := by
          rw [← hS3_coeff]
          exact hS3
        obtain ⟨term, _, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne3
        rcases term with ⟨i1, z1⟩
        obtain ⟨z2, hz2, hy_ne⟩ := hmap_nonzero z1
          ((q i1 ds.2 ns.2).mapRange (fun c' => p ds.1 ns.1 (i1, z1) * c') (mul_zero _))
          hterm_ne
        have hprod_ne :
            (((p ds.1 ns.1 (i1, z1)) * (q i1 ds.2 ns.2 (a0, z2))).coeff k) ≠ 0 := by
          have hy := hy_ne
          rw [Finsupp.mapRange_apply] at hy
          exact hy
        have hcoeff_mul : (∑ kp ∈ Finset.antidiagonal k,
            (p ds.1 ns.1 (i1, z1)).coeff kp.1 *
              (q i1 ds.2 ns.2 (a0, z2)).coeff kp.2) ≠ 0 := by
          rw [← Polynomial.coeff_mul]
          exact hprod_ne
        obtain ⟨kp, hkp_mem, hkp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_mul
        have hk1 : (p ds.1 ns.1 (i1, z1)).coeff kp.1 ≠ 0 := by
          intro h0
          exact hkp_ne (by rw [h0, zero_mul])
        have hk2 : (q i1 ds.2 ns.2 (a0, z2)).coeff kp.2 ≠ 0 := by
          intro h0
          exact hkp_ne (by rw [h0, mul_zero])
        have hk_sum : kp.1 + kp.2 = k :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hkp_mem
        have hpeq := hpw ds.1 ns.1 i1 z1 kp.1 hk1
        have hqeq := hqw i1 ds.2 ns.2 a0 z2 kp.2 hk2
        have hds_add : ds.1 + ds.2 = d :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hds
        have hns_add : ns.1 + ns.2 = m :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hns
        have hcurved : curve d = curve ds.1 + curve ds.2 := by
          rw [← hds_add]
          exact hcurve ds.1 ds.2
        have hweight : m.sum (fun j e => (e : ℤ) * theta j) =
            ns.1.sum (fun j e => (e : ℤ) * theta j) +
              ns.2.sum (fun j e => (e : ℤ) * theta j) := by
          rw [← hns_add]
          exact Finsupp.sum_add_index' (h := fun (j : J) (e : ℕ) => (e : ℤ) * theta j)
            (by intro j; simp) (by intro j e1 e2; push_cast; ring)
        have hzcast : (z : ℤ) = (z2 : ℤ) + (z1 : ℤ) := by
          rw [hz2]
          push_cast
          ring
        have hkcast : (k : ℤ) = (kp.1 : ℤ) + (kp.2 : ℤ) := by
          rw [← hk_sum]
          push_cast
          ring
        rw [hcurved, hweight, hzcast, hkcast]
        linarith [hpeq, hqeq]

end HodgeAtoms
