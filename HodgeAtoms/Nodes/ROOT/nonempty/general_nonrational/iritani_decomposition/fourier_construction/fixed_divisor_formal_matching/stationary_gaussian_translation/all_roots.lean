module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.derivation_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.one_root
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The translation identity for the normal factor of several roots: over the
polynomial ring in `s`, with each root moved affinely as `eps_i + w_i s`, the
coefficientwise `s`-derivative of the weighted stationary normal factor plus
`x^2` times its series derivative is `-x (rho(s)/z + d/2)` times the normal
factor, where `rho(s)` is the sum of the affine roots and `d` is the number of
roots. -/
@[blueprint "stationary_gaussian_translation.all_roots"]
theorem stationaryGaussianTranslation_allRoots {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Fintype ι] (w : ι → ℚˣ) (ε : ι → R) (z : Rˣ) :
    coeffwiseUDerivative
        (weightedStationaryNormalFactor w
          (fun i => Polynomial.C (ε i) +
            Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) +
      PowerSeries.X ^ 2 * PowerSeries.derivative
        (weightedStationaryNormalFactor w
          (fun i => Polynomial.C (ε i) +
            Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) =
    -PowerSeries.X *
      (PowerSeries.C ((∑ i, (Polynomial.C (ε i) +
              Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)) *
          (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) :
            Polynomial R)) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) ((Fintype.card ι : ℚ) / 2))) *
      weightedStationaryNormalFactor w
        (fun i => Polynomial.C (ε i) +
          Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)
        (Units.map Polynomial.C.toMonoidHom z) := by
  classical
  set rootsS : ι → Polynomial R := fun i => Polynomial.C (ε i) +
    Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X with hrootsdef
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set zInvS : Polynomial R := (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set NFS : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor w rootsS zS with hNFSdef
  set F : ι → PowerSeries (Polynomial R) := fun i =>
    weightedStationaryNormalFactor (fun _ : Unit => w i) (fun _ => rootsS i) zS with hFdef
  set G : ι → PowerSeries (Polynomial R) := fun i =>
    -PowerSeries.X * (PowerSeries.C (rootsS i * zInvS) +
      PowerSeries.C (algebraMap ℚ (Polynomial R) (1 / 2))) with hGdef
  have hNFprod : NFS = ∏ i, F i := by
    rw [hNFSdef, weightedStationaryNormalFactor_eq]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (weightedStationaryNormalFactor_unit_eq (w i) (rootsS i) zS).symm
  have hFidentity : ∀ i, coeffwiseUDerivative (F i) +
      PowerSeries.X ^ 2 * PowerSeries.derivative (F i) = G i * F i := by
    intro i
    exact stationaryGaussianTranslation_oneRoot (w i) (ε i) z
  have hprod := stationaryGaussianTranslation_prod_logDerivation F G hFidentity
  have hconst : (∑ _i : ι, PowerSeries.C (algebraMap ℚ (Polynomial R) (1 / 2))) =
      PowerSeries.C (algebraMap ℚ (Polynomial R) ((Fintype.card ι : ℚ) / 2)) := by
    rw [Finset.sum_const, Finset.card_univ, ← map_nsmul]
    congr 1
    rw [nsmul_eq_mul, ← map_natCast (algebraMap ℚ (Polynomial R)) (Fintype.card ι),
      ← map_mul]
    congr 1
    ring
  have hsum : (∑ i, G i) =
      -PowerSeries.X * (PowerSeries.C ((∑ i, rootsS i) * zInvS) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) ((Fintype.card ι : ℚ) / 2))) := by
    simp only [hGdef]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul, hconst]
  have hsumroots : (∑ i, rootsS i) =
      ∑ i, (Polynomial.C (ε i) +
        Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X) := rfl
  rw [hNFprod, hprod, hsum, hsumroots]

end HodgeAtoms
