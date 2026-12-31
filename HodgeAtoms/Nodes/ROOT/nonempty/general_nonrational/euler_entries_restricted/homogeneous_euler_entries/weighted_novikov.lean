module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.finite_homogeneous_subring

@[expose] public section

namespace HodgeAtoms

variable {M : Type*} {V : Type*} {K : Type*} [AddCommMonoid M] [Fintype V] [CommRing K] {e : M →+ ℝ}

/-- A polynomial-coefficient Novikov series of a single weight lies in the subring of finite sums
of weighted homogeneous series. -/
theorem mem_finiteHomogeneousSubring_of_weighted
    (g : M →+ ℤ) (w : V → ℤ) (a : TauCeti.NovikovSeries (MvPowerSeries V K) M e) (k : ℤ)
    (hC : ∀ β, a.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial V K →+* MvPowerSeries V K).range)
    (hW : ∀ β (I : V →₀ ℕ), MvPowerSeries.coeff I (a.coeff β) ≠ 0 →
      g β + ∑ v, w v * (I v : ℤ) = k) :
    a ∈ Classical.choose (finite_homogeneous_subring M V K e g w) := by
  classical
  have hspec := Classical.choose_spec (finite_homogeneous_subring M V K e g w)
  refine (hspec.1 a).2 ⟨1, fun _ => a, fun _ => k, fun _ => ⟨hC, fun β I hne => ?_⟩, by simp⟩
  rw [← hW β I hne, Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_comm]

/-- Multiplying a weighted series by a constant-class monomial `c x_v` adds the weight of `v`. -/
theorem weighted_single_monomial_mul
    (g : M → ℤ) (wt : V → ℤ) (a : TauCeti.NovikovSeries (MvPowerSeries V K) M e) (k : ℤ)
    (c : K) (v : V)
    (hC : ∀ β, a.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial V K →+* MvPowerSeries V K).range)
    (hW : ∀ β (I : V →₀ ℕ), MvPowerSeries.coeff I (a.coeff β) ≠ 0 →
      g β + ∑ u, wt u * (I u : ℤ) = k) :
    let b : TauCeti.NovikovSeries (MvPowerSeries V K) M e :=
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.monomial (Finsupp.single v 1) c) * a
    (∀ β, b.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial V K →+* MvPowerSeries V K).range) ∧
    ∀ β (I : V →₀ ℕ), MvPowerSeries.coeff I (b.coeff β) ≠ 0 →
      g β + ∑ u, wt u * (I u : ℤ) = k + wt v := by
  classical
  intro b
  have hb : ∀ β, b.coeff β = a.coeff β * MvPowerSeries.monomial (Finsupp.single v 1) c := by
    intro β
    simp only [b]
    rw [mul_comm, TauCeti.NovikovSeries.coeff_mul_single_zero]
  refine ⟨fun β => ?_, fun β I hne => ?_⟩
  · rw [hb]
    refine Subring.mul_mem _ (hC β) ⟨MvPolynomial.monomial (Finsupp.single v 1) c, ?_⟩
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
  · rw [hb, MvPowerSeries.coeff_mul_monomial] at hne
    split_ifs at hne with hle
    · have hI' : MvPowerSeries.coeff (I - Finsupp.single v 1) (a.coeff β) ≠ 0 :=
        left_ne_zero_of_mul hne
      have hk := hW β _ hI'
      have hI : I = (I - Finsupp.single v 1) + Finsupp.single v 1 :=
        (tsub_add_cancel_of_le hle).symm
      have hshift : ∀ J : V →₀ ℕ, ∑ u, wt u * ((J + Finsupp.single v 1 : V →₀ ℕ) u : ℤ) =
          ∑ u, wt u * (J u : ℤ) + wt v := by
        intro J
        simp [mul_add, Finset.sum_add_distrib, Finsupp.single_apply]
      have hsum := hshift (I - Finsupp.single v 1)
      rw [← hI] at hsum
      rw [hsum, ← add_assoc, hk]
    · exact absurd rfl hne

end HodgeAtoms
