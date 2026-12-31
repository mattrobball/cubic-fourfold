module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank.api
import TauCeti.Algebra.Polynomial.Laurent.Basic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial
namespace HodgeAtoms
open QRR

/-- The numerical inverse-Euler correlator agrees with the Laurent correlator
in the Euler normalization of QRR, for every finite family of nonzero weights. -/
theorem inverseEulerTwistedCorrelator_eq_qrr (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (m : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom)
    (a : Fin m → CohomologyRing F) (k : Fin m → ℕ) :
    (inverseEulerTwistedCorrelator F W hW V m k).2 d a =
      eulerNormalizationTwistedCorrelator F hW V m d a k := by
  classical
  have factor (R : W → ℤ) :
      AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
        (LaurentPolynomial.C (∏ α : W, ((α : ℤ) : ℚ) ^ (-R α)) *
          LaurentPolynomial.T (-∑ α : W, R α)) =
      ∏ α : W, equivariantEulerFactor α (-R α) := by
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.map_single,
      LaurentPolynomial.single_eq_C_mul_T]
    simp only [equivariantEulerFactor_def, Finset.prod_mul_distrib, ← map_prod,
      ← LaurentPolynomial.T_sum, Finset.sum_neg_distrib]
    refine congrArg (fun z : ℂ => LaurentPolynomial.C z * LaurentPolynomial.T (-∑ α : W, R α)) ?_
    change algebraMap ℚ ℂ (∏ α : W, ((α : ℤ) : ℚ) ^ (-R α)) =
      ∏ α : W, ((α : ℤ) : ℂ) ^ (-R α)
    rw [map_prod]
    exact Finset.prod_congr rfl fun α _ => by rw [map_zpow₀, map_intCast]
  rw [inverseEulerTwistedCorrelator_snd, eulerNormalizationTwistedCorrelator_def]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hrank : AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
      (inverseEulerRankFactor β W V) =
      ∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V α))) := by
    let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
    letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
    let R : W → ℤ := fun α => genusZeroIndexRank F.over hd.choose (V α) β
    rw [inverseEulerRankFactor_def]
    refine (factor R).trans (Finset.prod_congr rfl fun α _ => ?_)
    refine congrArg (equivariantEulerFactor α) (congrArg Neg.neg ?_)
    rw [stableMapIndexVirtualRank_def]
    exact genusZeroIndexRank_fixedRank F.over hd.choose
      (r := (exists_isConstantRank F (V α)).choose)
      ⟨V α, (exists_isConstantRank F (V α)).choose_spec⟩ β
  rw [eulerTwistedCorrelatorFixedClass_def, polyInvLambdaToLaurent_def, hrank]
  rfl

end HodgeAtoms
