module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.virtual_rank
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

/-- The Euler-normalized twisted correlator at a numerical class `d` is the product of the
rank factor `∏_α (αλ)^(-rank V_α)`, the Euler normalization weight at `d`, and the normalized
twisted correlator (read in Laurent polynomials), the input insertions being unchanged. -/
theorem eulerNormalizationTwistedCorrelator_scaling (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom)
    (a : Fin m → CohomologyRing F) (k : Fin m → ℕ) :
    eulerNormalizationTwistedCorrelator F hW V m d a k =
      (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
        eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) *
        polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k) := by
  have hfactor : ∀ (α : W) (j k : ℤ),
      equivariantEulerFactor (α : ℤ) (j + k) =
        equivariantEulerFactor (α : ℤ) j * equivariantEulerFactor (α : ℤ) k := by
    intro α j k
    have hα : ((α : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (α : ℤ) ≠ 0 from fun h => hW (h ▸ α.2))
    simp only [equivariantEulerFactor_def, zpow_add₀ hα, map_mul, LaurentPolynomial.T_add]
    ring
  have htw : twistedCorrelators F hW V m d a k =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrTwistedCorrelator F W hW V m k).1 β a :=
    qrrTwistedCorrelator_snd_apply_eq_sum F hW V m d a k
  calc eulerNormalizationTwistedCorrelator F hW V m d a k
      = ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
          eulerTwistedCorrelatorFixedClass F hW V m β a k :=
        eulerNormalizationTwistedCorrelator_def F hW V m d a k
    _ = ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
          (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
            eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) *
            polyInvLambdaToLaurent ((qrrTwistedCorrelator F W hW V m k).1 β a) := by
        refine Finset.sum_congr rfl fun β hβmem => ?_
        have hβ : β ∈ representedStableMapHomologyClasses F.over d :=
          (representedStableMapHomologyClasses_finite F d).mem_toFinset.mp hβmem
        rw [eulerTwistedCorrelatorFixedClass_def]
        have hprod :
            (∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V α)))) =
              (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
                (∏ α : W, equivariantEulerFactor α (-(bundleFirstChernDegree F (V α) d))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun α _ => ?_
          rw [stableMapIndexVirtualRank_eq_bundleRank_add_bundleFirstChernDegree F m β (V α) d hβ]
          have hneg : (-((bundleRank F (V α) : ℤ) + bundleFirstChernDegree F (V α) d)) =
              (-(bundleRank F (V α) : ℤ)) + (-(bundleFirstChernDegree F (V α) d)) := by ring
          rw [hneg, hfactor]
        rw [hprod, eulerNormalizationWeight_apply]
        simp only [toAdd_ofAdd]
    _ = ((∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
          eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) *
          ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
            polyInvLambdaToLaurent ((qrrTwistedCorrelator F W hW V m k).1 β a) := by
        rw [Finset.mul_sum]
    _ = ((∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
          eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) *
          polyInvLambdaToLaurent
            (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
              (qrrTwistedCorrelator F W hW V m k).1 β a) := by
        rw [map_sum]
    _ = (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
          eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) *
          polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k) := by
        rw [htw]

end HodgeAtoms.QRR
