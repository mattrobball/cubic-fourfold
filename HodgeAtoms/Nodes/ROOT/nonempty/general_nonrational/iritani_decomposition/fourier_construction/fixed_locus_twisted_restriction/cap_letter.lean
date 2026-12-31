module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weighted_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_pull_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract

public section
open AlgebraicTopology.Singular
namespace HodgeAtoms

/-- A Borel insertion restricted to a fixed target gives the same polynomial
after pullback along any map between trivial actions. -/
theorem bigJFixed_cap_letter {L Y : Type} [TopologicalSpace L] [TopologicalSpace Y]
    [MulAction ℂˣ L] [ContinuousSMul ℂˣ L] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (tl : ∀ (t : ℂˣ) (x : L), t • x = x)
    (g : C(L,Y)) (hg : ∀ (t : ℂˣ) (x : L), g (t • x) = t • g x)
    (b : BorelCohomologyRing Y ℂ)
    {A : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (ta : ∀ (t : ℂˣ) (x : A), t • x = x) (r : C(A,L))
    (f : C(A,Y)) (hf : ∀ (t : ℂˣ) (x : A), f (t • x) = t • f x) (he : f = g.comp r) :
    ((borelTrivialActionPolynomialEquiv L tl).symm
      (borelCohomologyRingPullback (R := ℂ) g hg b)).map (ordinaryCohomologyPullback ℂ r).toRingHom =
    (borelTrivialActionPolynomialEquiv A ta).symm
      (borelCohomologyRingPullback (R := ℂ) f hf b) := by
  subst f
  let E := borelTrivialActionPolynomialEquiv L tl
  have hr : ∀ (t : ℂˣ) (x : A), r (t • x) = t • r x := fun t x => by rw [ta,tl]
  let D := borelTrivialActionPolynomialEquiv A ta
  let pull := borelCohomologyRingPullback (R := ℂ) r hr
  have nat (q : Polynomial (OrdinaryCohomologyRing L ℂ)) :
      q.map (ordinaryCohomologyPullback ℂ r).toRingHom = D.symm (pull (E q)) := by
    induction q using Polynomial.induction_on' with
    | add x y hx hy => rw [Polynomial.map_add, hx, hy, map_add, map_add, map_add]
    | monomial n x =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, show E Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec L tl).2,
        show pull (borelLambda L ℂ) = _ from borelCohomologyRingPullback_lambda _ hr,
        ← (borelTrivialActionPolynomialEquiv_spec A ta).2,
        show E (Polynomial.C x) = _ from (borelTrivialActionPolynomialEquiv_spec L tl).1 x,
        show pull _ = _ from borelCohomologyRingPullback_ordinaryToBorel ta tl r hr x,
        ← (borelTrivialActionPolynomialEquiv_spec A ta).1]
      simp only [D, RingEquiv.symm_apply_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [nat, show E _ = _ from E.apply_symm_apply _]
  rw [borelCohomologyRingPullback_comp g hg r hr hf]

end HodgeAtoms
