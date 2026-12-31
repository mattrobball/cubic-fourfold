module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open HodgeAtoms.QRR

namespace HodgeAtoms

/-- The geometric inverse-Euler correlator agrees with the normalized Euler
stage correlator after permuting the inputs. This is the rank comparison in
the proof of inverse-Euler quantum Riemann-Roch. -/
theorem eulerTwistedCorrelator_eq_eulerNormalizationTwistedCorrelator
    (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    (fun m (d : effectiveNumericalCurveClasses F.over.hom) a k =>
      eulerTwistedCorrelator F W hW V m k d a) =
      eulerNormalizationTwistedCorrelator F hW V := by
  have hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  have := hd.choose_spec
  have : SecondCountableTopology (ComplexPoint F.over) :=
    @ComplexPoint.secondCountableTopology F.over _ _
      (SmoothOfRelativeDimension.smooth hd.choose F.over.hom)
  funext m d a k
  rw [eulerTwistedCorrelator_def, inverseEulerTwistedCorrelator_snd,
    eulerNormalizationTwistedCorrelator_def]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eulerTwistedCorrelatorFixedClass_def,
    LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, ← polyInvLambdaToLaurent_def]
  have hvrf : ∀ α : W,
      genusZeroIndexRank F.over hd.choose (V α) β =
        stableMapIndexVirtualRank F m β (V α) := by
    intro α
    rw [genusZeroIndexRank_apply F.over hd.choose (V α) β, stableMapIndexVirtualRank_def]
    dsimp only []
    have hX : (V α).rank (genericPoint F.over.left) =
        (exists_isConstantRank F (V α)).choose :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).1
        (exists_isConstantRank F (V α)).choose_spec _
    have hchern : ∀ {q c : ℕ} (qeq : q = c)
        (hq : FiniteLocallyFreeSheaf.isConstantRank F.scheme q (V α))
        (hc : FiniteLocallyFreeSheaf.isConstantRank F.scheme c (V α)),
        algebraicVectorBundleFirstChernClass F.over hd.choose q ⟨V α, hq⟩ =
          algebraicVectorBundleFirstChernClass F.over hd.choose c ⟨V α, hc⟩ := by
      intro q c qeq hq hc
      subst qeq
      rfl
    rw [hchern hX (isConstantRank_rank_genericPoint (V α))
      (exists_isConstantRank F (V α)).choose_spec, hX]
  have hmap : AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
      (inverseEulerRankFactor β W V) =
      ∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V α))) := by
    rw [inverseEulerRankFactor_def]
    change AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
        (LaurentPolynomial.C (∏ α : W, ((α : ℤ) : ℚ) ^
            (-genusZeroIndexRank F.over hd.choose (V α) β)) *
          LaurentPolynomial.T (-∑ α : W, genusZeroIndexRank F.over hd.choose (V α) β)) = _
    simp only [hvrf]
    have key' : ∀ u : ℚ, ∀ v : ℤ,
        AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
            (LaurentPolynomial.C u * LaurentPolynomial.T v) =
          LaurentPolynomial.T v * LaurentPolynomial.C (algebraMap ℚ ℂ u) := by
      intro u v
      show AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
          (AddMonoidAlgebra.single 0 u * AddMonoidAlgebra.single v 1) =
        AddMonoidAlgebra.single v 1 *
          AddMonoidAlgebra.single 0 (algebraMap ℚ ℂ u)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        AddMonoidAlgebra.map_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      rfl
    rw [key']
    have hT : ∀ {s : Finset W} (f : W → ℤ),
        (∏ α ∈ s, LaurentPolynomial.T (f α) : LaurentPolynomial ℂ) =
          (LaurentPolynomial.T (∑ α ∈ s, f α) : LaurentPolynomial ℂ) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [LaurentPolynomial.T_zero]
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← LaurentPolynomial.T_add]
    have e : algebraMap ℚ ℂ = Rat.castHom ℂ := Subsingleton.elim _ _
    rw [e, Rat.coe_castHom]
    simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_intCast]
    have step : (∏ α : W, LaurentPolynomial.C (((α : ℤ) : ℂ) ^ (-(stableMapIndexVirtualRank F m β (V α)))) *
          LaurentPolynomial.T (-(stableMapIndexVirtualRank F m β (V α)))) =
        ∏ α : W, equivariantEulerFactor (↑α) (-(stableMapIndexVirtualRank F m β (V α))) := by
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [equivariantEulerFactor_def]
    rw [← step, Finset.prod_mul_distrib, ← map_prod, hT,
      Finset.sum_neg_distrib, mul_comm]
  rw [hmap]

end HodgeAtoms
