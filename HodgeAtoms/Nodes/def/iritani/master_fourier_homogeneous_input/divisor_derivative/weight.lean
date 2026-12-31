module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.input
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.input.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic

public section

namespace HodgeAtoms

/-- If `p` has weight `w` and the product of the direction with the basis section `i` has weight
`degree i + 2`, then the derivative input of `p` has weight `w + 2`. -/
theorem fourierPositiveInputWeight_divisorDerivativeInput
    {D I J : Type} [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (curve : D → ℤ) (hcurve : ∀ x y, curve (x + y) = curve x + curve y)
    (theta : J → ℤ) (degree : I → ℕ) (χ : D → ℂ)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hq : ∀ i, FourierPositiveInputWeight curve theta degree (degree i + 2) (q i))
    (w : ℤ) (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hp : FourierPositiveInputWeight curve theta degree w p) :
    FourierPositiveInputWeight curve theta degree (w + 2)
      (divisorDerivativeInput theta (fun d => Polynomial.C (χ d)) q p) := by
  classical
  rw [fourierPositiveInputWeight_iff]
  constructor
  · intro d m hbad
    rw [divisorDerivativeInput_apply, if_pos hbad]
  · intro d m a z k hcoef
    obtain ⟨_, hpw⟩ := (fourierPositiveInputWeight_iff curve theta degree w p).mp hp
    have hqw : ∀ (i : I) (d : D) (m : J →₀ ℕ) (a : I) (z k : ℕ),
        ((q i d m (a, z)).coeff k) ≠ 0 →
        curve d + m.sum (fun j e => (e : ℤ) * theta j) + degree a + 2 * (z : ℤ) +
          2 * (k : ℤ) = (degree i : ℤ) + 2 := by
      intro i
      exact ((fourierPositiveInputWeight_iff curve theta degree
        (degree i + 2) (q i)).mp (hq i)).2
    by_cases hbad : ∃ j, Odd (theta j) ∧ 1 < m j
    · rw [divisorDerivativeInput_apply, if_pos hbad] at hcoef
      exact (hcoef (by simp)).elim
    · let F : (D × D) → ((J →₀ ℕ) × (J →₀ ℕ)) → (I × ℕ) →₀ Polynomial ℂ :=
        fun ds ns =>
          ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) •
            (p ds.1 ns.1).sum fun term x =>
              (x • q term.1 ds.2 ns.2).mapDomain
                (fun u : I × ℕ => (u.1, u.2 + term.2))
      let S1 : (I × ℕ) →₀ Polynomial ℂ :=
        Polynomial.C (χ d) • (p d m).mapDomain (fun u : I × ℕ => (u.1, u.2 + 1))
      let S2 : (I × ℕ) →₀ Polynomial ℂ :=
        ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m, F ds ns
      have hS : divisorDerivativeInput theta (fun d => Polynomial.C (χ d)) q p d m = S1 + S2 := by
        rw [divisorDerivativeInput_apply, if_neg hbad]
      have hcoef_sum :
          ((divisorDerivativeInput theta (fun d => Polynomial.C (χ d)) q p d m (a, z)).coeff k)
            = ((S1 (a, z)).coeff k) + ((S2 (a, z)).coeff k) := by
        rw [hS, Finsupp.add_apply, Polynomial.coeff_add]
      have hmap_nonzero : ∀ (z1 : ℕ) (v : (I × ℕ) →₀ Polynomial ℂ),
          (((v.mapDomain (fun u : I × ℕ => (u.1, u.2 + z1))) (a, z)).coeff k) ≠ 0 →
          ∃ z2 : ℕ, z = z2 + z1 ∧ ((v (a, z2)).coeff k) ≠ 0 := by
        intro z1 v hv
        let f : I × ℕ → I × ℕ := fun u => (u.1, u.2 + z1)
        have hf_inj : Function.Injective f := by
          intro p1 p2 h
          dsimp only [f] at h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Nat.add_right_cancel h.2)
        change (((v.mapDomain f) (a, z)).coeff k) ≠ 0 at hv
        have hne : v.mapDomain f (a, z) ≠ 0 := by
          intro h0
          apply hv
          rw [h0]
          simp
        obtain ⟨u, hu⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (f := f) hne
        obtain ⟨a', z2⟩ := u
        dsimp only [f] at hu
        have hz : z2 + z1 = z := congrArg Prod.snd hu
        refine ⟨z2, hz.symm, ?_⟩
        have hv' : ((v.mapDomain f (f (a, z2))).coeff k) ≠ 0 := by
          have hpt : f (a, z2) = (a, z) := by
            dsimp only [f]
            exact Prod.ext rfl hz
          rw [hpt]
          exact hv
        rw [Finsupp.mapDomain_apply_of_injective hf_inj v (a, z2)] at hv'
        exact hv'
      by_cases hS1 : ((S1 (a, z)).coeff k) ≠ 0
      · have hS1_val : ((S1 (a, z)).coeff k)
            = χ d * ((((p d m).mapDomain (fun u : I × ℕ => (u.1, u.2 + 1)))
                (a, z)).coeff k) := by
          simp only [S1, Finsupp.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]
        have hmapcoeff :
            ((((p d m).mapDomain (fun u : I × ℕ => (u.1, u.2 + 1)))
              (a, z)).coeff k) ≠ 0 := by
          intro h0
          exact hS1 (by rw [hS1_val, h0, mul_zero])
        obtain ⟨z', hz', hpnz⟩ := hmap_nonzero 1 (p d m) hmapcoeff
        have hpeq := hpw d m a z' k hpnz
        have hzcast : (z : ℤ) = (z' : ℤ) + 1 := by
          rw [hz']
          push_cast
          ring
        rw [hzcast]
        linarith
      · have hS10 : ((S1 (a, z)).coeff k) = 0 := not_not.mp hS1
        have hS2 : ((S2 (a, z)).coeff k) ≠ 0 := by
          intro h0
          exact hcoef (by rw [hcoef_sum, hS10, h0, zero_add])
        have hS2_coef :
            ((S2 (a, z)).coeff k)
              = ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
                  ((F ds ns (a, z)).coeff k) := by
          dsimp only [S2]
          simp only [Finset.sum_apply', Polynomial.finsetSum_coeff]
        have hsum_ne : (∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
            ((F ds ns (a, z)).coeff k)) ≠ 0 := by
          rw [← hS2_coef]
          exact hS2
        obtain ⟨ds, hds, hds_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        obtain ⟨ns, hns, hns_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hds_ne
        let S3 : (I × ℕ) →₀ Polynomial ℂ :=
          (p ds.1 ns.1).sum fun term x =>
            (x • q term.1 ds.2 ns.2).mapDomain
              (fun u : I × ℕ => (u.1, u.2 + term.2))
        have hF_coeff : ((F ds ns (a, z)).coeff k)
            = ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • ((S3 (a, z)).coeff k) := by
          dsimp only [F, S3]
          rw [Finsupp.smul_apply]
          exact AddMonoidAlgebra.coeff_smul_apply _ _ _
        have hS3 : ((S3 (a, z)).coeff k) ≠ 0 := by
          intro h0
          exact hns_ne (by rw [hF_coeff, h0, smul_zero])
        have hS3_coeff :
            ((S3 (a, z)).coeff k)
              = ∑ term ∈ (p ds.1 ns.1).support,
                  ((((p ds.1 ns.1 term) • q term.1 ds.2 ns.2).mapDomain
                      (fun u : I × ℕ => (u.1, u.2 + term.2))) (a, z)).coeff k := by
          dsimp only [S3]
          rw [Finsupp.sum_apply, Finsupp.sum, Polynomial.finsetSum_coeff]
        have hsum_ne3 : (∑ term ∈ (p ds.1 ns.1).support,
            ((((p ds.1 ns.1 term) • q term.1 ds.2 ns.2).mapDomain
                (fun u : I × ℕ => (u.1, u.2 + term.2))) (a, z)).coeff k) ≠ 0 := by
          rw [← hS3_coeff]
          exact hS3
        obtain ⟨term, _, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne3
        rcases term with ⟨i1, z1⟩
        obtain ⟨z2, hz2, hy_ne⟩ := hmap_nonzero z1
          ((p ds.1 ns.1 (i1, z1)) • q i1 ds.2 ns.2) hterm_ne
        have hprod_ne :
            (((p ds.1 ns.1 (i1, z1)) * (q i1 ds.2 ns.2 (a, z2))).coeff k) ≠ 0 := by
          have hy := hy_ne
          rw [Finsupp.smul_apply, smul_eq_mul] at hy
          exact hy
        have hcoeff_mul : (∑ kp ∈ Finset.antidiagonal k,
            (p ds.1 ns.1 (i1, z1)).coeff kp.1 *
              (q i1 ds.2 ns.2 (a, z2)).coeff kp.2) ≠ 0 := by
          rw [← Polynomial.coeff_mul]
          exact hprod_ne
        obtain ⟨kp, hkp_mem, hkp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_mul
        have hk1 : (p ds.1 ns.1 (i1, z1)).coeff kp.1 ≠ 0 := by
          intro h0
          exact hkp_ne (by rw [h0, zero_mul])
        have hk2 : (q i1 ds.2 ns.2 (a, z2)).coeff kp.2 ≠ 0 := by
          intro h0
          exact hkp_ne (by rw [h0, mul_zero])
        have hk_sum : kp.1 + kp.2 = k :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hkp_mem
        have hpeq := hpw ds.1 ns.1 i1 z1 kp.1 hk1
        have hqeq := hqw i1 ds.2 ns.2 a z2 kp.2 hk2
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
