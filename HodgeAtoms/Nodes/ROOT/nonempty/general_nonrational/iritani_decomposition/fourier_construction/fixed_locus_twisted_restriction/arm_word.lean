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

/-- At a fixed test target the ordered arm word has the sum parity.
Its pullback to any trivially acted upon space is the Borel word there. -/
theorem bigJFixed_arm_word {L Y : Type} [TopologicalSpace L] [TopologicalSpace Y]
    [MulAction ℂˣ L] [ContinuousSMul ℂˣ L] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (tl : ∀ (t : ℂˣ) (x : L), t • x = x)
    {k : ℕ} (g : Fin k → C(L,Y)) (hg : ∀ i (t : ℂˣ) (x : L), g i (t • x) = t • g i x)
    (b : Fin k → BorelCohomologyRing Y ℂ) (d : Fin k → ℕ) (hb : ∀ i j, j ≠ d i → b i j = 0) :
    let w := (List.ofFn fun i => (borelTrivialActionPolynomialEquiv L tl).symm
      (borelCohomologyRingPullback (R := ℂ) (g i) (hg i) (b i))).prod
    w.map (ordinaryCohomologyParity L).toRingEquiv.toRingHom = (-1 : ℂ)^(∑ i, d i) • w ∧
    ∀ {A : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (ta : ∀ (t : ℂˣ) (x : A), t • x = x) (r : C(A,L))
      (f : Fin k → C(A,Y)) (hf : ∀ i (t : ℂˣ) (x : A), f i (t • x) = t • f i x),
      (∀ i, f i = (g i).comp r) →
      w.map (ordinaryCohomologyPullback ℂ r).toRingHom =
        (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A ta).symm
          (borelCohomologyRingPullback (R := ℂ) (f i) (hf i) (b i))).prod := by
  intro w
  let E := borelTrivialActionPolynomialEquiv L tl
  let p := fun i => E.symm (borelCohomologyRingPullback (R := ℂ) (g i) (hg i) (b i))
  constructor
  · let θ := (ordinaryCohomologyParity L).toRingEquiv.toRingHom
    have hp (i) : (p i).map θ = (-1 : ℂ)^d i • p i := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      rw [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply]
      exact bigJFixed_restrict_parity tl (g i) (hg i) (b i) _ (hb i) n
    change (List.ofFn p).prod.map θ = (-1 : ℂ)^(∑ i, d i) • (List.ofFn p).prod
    clear_value p
    clear w hb b hg g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons, Polynomial.map_mul, hp,
        ih (fun i => d i.succ) (fun i => p i.succ) (fun i => hp i.succ),
        Fin.sum_univ_succ, pow_add, smul_mul_assoc, mul_smul_comm, mul_smul]
  · intro A _ _ _ ta r f hf he
    have hfe : f = fun i => (g i).comp r := funext he
    subst f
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
    change (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ r).toRingHom) (List.ofFn p).prod = _
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    change (p i).map _ = _
    rw [nat, show E (p i) = _ from E.apply_symm_apply _]
    rw [borelCohomologyRingPullback_comp (g i) (hg i) r hr (hf i)]

end HodgeAtoms
