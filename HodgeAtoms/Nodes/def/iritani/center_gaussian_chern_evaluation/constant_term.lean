module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.center_stationary_term.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment

public section

namespace HodgeAtoms

open scoped BigOperators

private theorem finsupp_eq_zero_of_weighted_sum (f : ℕ →₀ ℕ) (c : ℕ)
    (h : (f.sum fun k n => (k + (c + 1)) * n) = 0) : f = 0 := by
  ext k
  by_contra hk
  have hk' : f k ≠ 0 := by simpa using hk
  have h1 := (Finset.sum_eq_zero_iff.mp h) k (Finsupp.mem_support_iff.mpr hk')
  rcases Nat.mul_eq_zero.mp h1 with h2 | h2
  · omega
  · exact hk' h2

/-- The stationary summand of index zero at order zero is one. -/
private theorem centerStationaryTerm_index_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R) :
    centerStationaryTerm r j z roots 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = 1 := by
  rw [centerStationaryTerm_def]
  simp [formalGaussianStationaryMoments_coeff, PowerSeries.binomialSeries_coeff,
    bernoulliStirlingStationaryExpansion_constantCoeff, PowerSeries.coeff_monomial]

/-- At order zero every other summand with nonnegative input power vanishes. -/
private theorem centerStationaryTerm_zero_eq_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R) (i : CenterStationaryIndex r)
    (hi : 0 ≤ i.inputPower) (hne : i ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) :
    centerStationaryTerm r j z roots 0 i = 0 := by
  rw [centerStationaryTerm_def]
  dsimp only
  refine ite_eq_right ?_
  rintro ⟨hdeg, hu⟩
  apply hne
  obtain ⟨p, ph, lg, bi, st, iv, s, ja, d, m⟩ := i
  dsimp only at hdeg hu hi
  have hp : p = 0 := by omega
  have hph0 : (ph.sum fun k n => (k + 1) * n) = 0 := by omega
  have hs : s = 0 := by omega
  have hja : ja = 0 := by omega
  have hd : d = 0 := by omega
  have hN : (∑ a, (lg a).sum fun k n => (k + 1) * n) + (∑ a : Fin r, (bi a + iv a)) +
      (∑ a : Option (Fin r), st a) = 0 := by omega
  have hph : ph = 0 := finsupp_eq_zero_of_weighted_sum ph 0 hph0
  have hlg : lg = 0 := funext fun a => finsupp_eq_zero_of_weighted_sum (lg a) 0
    ((Finset.sum_eq_zero_iff.mp (show (∑ a, (lg a).sum fun k n => (k + 1) * n) = 0 by omega)) a
      (Finset.mem_univ a))
  have hbi (a : Fin r) : bi a + iv a = 0 :=
    (Finset.sum_eq_zero_iff.mp (show (∑ a : Fin r, (bi a + iv a)) = 0 by omega)) a
      (Finset.mem_univ a)
  have hst : st = 0 := funext fun a =>
    (Finset.sum_eq_zero_iff.mp (show (∑ a : Option (Fin r), st a) = 0 by omega)) a
      (Finset.mem_univ a)
  have hb : bi = 0 := funext fun a => by
    have := hbi a
    simp only [Pi.zero_apply]
    omega
  have hiv : iv = 0 := funext fun a => by
    have := hbi a
    simp only [Pi.zero_apply]
    omega
  subst hph hlg hst hb hiv hs hja hd hp
  have hm : m = 0 := by
    rw [Finsupp.sum_zero_index] at hu
    omega
  rw [hm]

/-- The center Gaussian of a series without negative powers has the same constant term. -/
@[blueprint "center_gaussian_chern_evaluation_constant_term"]
theorem centerGaussianChernEvaluation_coeff_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ)
    (ch : Fin r → R) (f : LaurentSeries R) (hf : ∀ k < 0, f.coeff k = 0) :
    (centerGaussianChernEvaluation r hr j z ch f).coeff 0 = f.coeff 0 := by
  have hram : (iritaniCenterRamifiedGaussianCoefficient r hr j
      (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X (f.map MvPolynomial.C)).coeff 0 =
      (MvPolynomial.C (f.coeff 0) : MvPolynomial (Fin r) R) := by
    rw [centerStationaryRamifiedCoefficientFinsum,
      finsum_eq_single _ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ?_, centerStationaryTerm_index_zero, one_mul]
    intro i hi
    by_cases hin : i.inputPower < 0
    · rw [hf _ hin, map_zero, mul_zero]
    · rw [centerStationaryTerm_zero_eq_zero r j _ _ i (not_lt.mp hin) hi, zero_mul]
  rw [centerGaussianChernEvaluation_coeff]
  have h : (⟨_, centerGaussianSymmetricCoefficients r hr j z f 0⟩ :
      MvPolynomial.symmetricSubalgebra (Fin r) R) = algebraMap R _ (f.coeff 0) :=
    Subtype.ext hram
  rw [h, AlgHom.commutes]
  rfl

end HodgeAtoms
