module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weighted_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Polynomial ℂ

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
local notation "B" => BorelCohomologyRing Y ℂ

/-- Expand the last insertion on a moving end through its fixed component,
retaining the earlier word on the left of each basis test. -/
theorem bigJFixed_movingEnd (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type)))
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (tF : ∀ (t : ℂˣ) (v : F), t • v = v)
    (j : C(F,Y)) (hj : ∀ (t : ℂˣ) (v : F), j (t • v) = t • j v)
    (r : C(A,F)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v)
    (he : g = j.comp r) (w : Polynomial (OrdinaryCohomologyRing A ℂ))
    {I : Type} [Fintype I] (φ : Module.Basis I ℂ (OrdinaryCohomologyRing F ℂ)) (x : B) :
    let p := (borelTrivialActionPolynomialEquiv F tF).symm
      (borelCohomologyRingPullback (R := ℂ) j hj x)
    bigJFixed_componentScalar A z (w * (borelTrivialActionPolynomialEquiv A tr).symm
        (borelCohomologyRingPullback (R := ℂ) g hg x)) =
      ∑ i, TensorProduct.rid ℂ Laur ((φ.coord i).lTensor Laur
          (TauCeti.toLaurentTensor ℂ (OrdinaryCohomologyRing F ℂ) p)) *
        bigJFixed_componentScalar A z (w * Polynomial.C (ordinaryCohomologyPullback ℂ r (φ i))) := by
  classical
  subst g
  intro p
  let E := borelTrivialActionPolynomialEquiv F tF
  let : Module Λ (BorelCohomologyRing F ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨P,hs,hP⟩ := bigJFixed_weightedTest A tr r hr z w
  have hc (a : OrdinaryCohomologyRing F ℂ) :
      P (E (Polynomial.C a)) =
        bigJFixed_componentScalar A z (w * Polynomial.C (ordinaryCohomologyPullback ℂ r a)) := by
    rw [hP, show E (Polynomial.C a) = _ from (borelTrivialActionPolynomialEquiv_spec F tF).1 a,
      borelCohomologyRingPullback_ordinaryToBorel tr tF r hr,
      ← (borelTrivialActionPolynomialEquiv_spec A tr).1, (borelTrivialActionPolynomialEquiv A tr).symm_apply_apply]
  have hm (n : ℕ) (c : ℂ) (a : OrdinaryCohomologyRing F ℂ) :
      E (Polynomial.monomial n (c • a)) = (Polynomial.monomial n c : Λ) • E (Polynomial.C a) := by
    change _ = Polynomial.aeval (borelLambda F ℂ) (Polynomial.monomial n c) * _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.X_pow_mul_C, Algebra.smul_def, map_mul, map_mul, map_mul, map_pow,
      map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      show E Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec F tF).2]
    have hC : E (Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c)) = algebraMap ℂ _ c :=
      ((borelTrivialActionPolynomialEquiv_spec _ tF).1 _).trans ((ordinaryToBorelCohomology _ tF).commutes c)
    rw [hC, ← mul_assoc, ← Algebra.commutes]
  have hp : borelCohomologyRingPullback (R := ℂ) j hj x = E p := (E.apply_symm_apply _).symm
  rw [borelCohomologyRingPullback_comp j hj r hr hg, hp, ← hP]
  clear hp
  generalize p = q
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, ha, hb, add_mul, Finset.sum_add_distrib]
  | monomial n a =>
    rw [TauCeti.toLaurentTensor_monomial]
    conv_lhs => rw [← φ.sum_repr a, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm, hs, hc]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def]
    rfl

end HodgeAtoms
