module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
namespace HodgeAtoms

/-- Read homogeneous convolution at infinity on the diagonal where the
two exponents sum to the same integer. -/
theorem bigJFixed_infinity_conv (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let E := borelTrivialActionPolynomialEquiv F (fun _ _ => rfl)
    ∀ (N : ℕ) (s : Finset ℕ) (c : ℕ → ℂ), (∀ j ∈ s, j ≤ N) →
    ∀ (a : ℤ → BorelCohomologyRing F ℂ) (k r : ℤ),
      let D := ∑ j ∈ s, MvPolynomial.C (c j) * MvPolynomial.X true ^ (N-j) *
        MvPolynomial.X false ^ j
      (Polynomial.toLaurent (E.symm
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) D).sum
          (fun j b => b * a (k-j))))).coeff (r+N-k) =
        ∑ j ∈ s, c j • (Polynomial.toLaurent (E.symm (a (k-j)))).coeff (r-(k-j)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro E N s c hs a k r
  let htriv : ∀ t : ℂˣ, ∀ x : F, t • x = x := fun _ _ => rfl
  have hc (z : ℂ) : E.symm (algebraMap ℂ _ z) =
      Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) z) :=
    E.symm_apply_eq.mpr (((borelTrivialActionPolynomialEquiv_spec F htriv).1 _).trans
      ((ordinaryToBorelCohomology F htriv).commutes z)).symm
  have hx : E.symm (borelLambda F ℂ) = Polynomial.X :=
    E.symm_apply_eq.mpr (borelTrivialActionPolynomialEquiv_spec F htriv).2.symm
  induction s using Finset.induction_on with
  | empty =>
    dsimp only
    rw [Finset.sum_empty, Finset.sum_empty, map_zero, Polynomial.sum_zero_index, map_zero, map_zero]
    rfl
  | insert j s hj ih =>
    have hjN := hs j (Finset.mem_insert_self j s)
    specialize ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    dsimp only at ih ⊢
    rw [Finset.sum_insert hj, Finset.sum_insert hj, map_add, Polynomial.sum_add_index _ _
      _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), map_add, map_add]
    refine congrArg₂ (· + ·) ?_ ih
    have hD : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.C (c j) * MvPolynomial.X true ^ (N-j) * MvPolynomial.X false ^ j) =
        Polynomial.monomial j (algebraMap ℂ (BorelCohomologyRing F ℂ) (c j) *
          borelLambda F ℂ ^ (N-j)) := by
      rw [map_mul, map_mul, map_pow, map_pow, borelLoopAlgebra_algebraMap_C F (c j),
      borelLoopAlgebra_algebraMap_X_true, borelLoopAlgebra_algebraMap_X_false,
      ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    change (Polynomial.toLaurent (E.symm (Polynomial.sum (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
      (MvPolynomial.C (c j) * MvPolynomial.X true ^ (N-j) * MvPolynomial.X false ^ j)) (fun i b => b * a (k-i))))).coeff (r+N-k) = _
    rw [hD, Polynomial.sum_monomial_index (n := j) _ (fun i b => b * a (k - (i : ℤ)))
      (zero_mul _)]
    simp only [map_mul, map_pow, hc, hx, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      LaurentPolynomial.T_pow, mul_one]
    rw [mul_assoc, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T, Algebra.smul_def,
      show r + N - k - (↑(N-j) : ℤ) = r - (k-j) by omega]

end HodgeAtoms
