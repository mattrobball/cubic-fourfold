module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
namespace HodgeAtoms
open scoped TensorProduct

/-- A polynomial numerator has the same double coefficients in both expansions. -/
theorem bigJFixed_polynomial_diagonal (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let E := borelTrivialActionPolynomialEquiv F (fun _ _ => rfl)
    ∀ (p : BorelLoopCohomologyRing F ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) e →
      ∀ k l : ℤ, (e.coeff (-l)).coeff k =
        (Polynomial.toLaurent (E.symm (if 0 ≤ k then p.coeff k.toNat else 0))).coeff l := by
  classical
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro E p e he
  let ι : BorelLoopCohomologyRing F ℂ →ₐ[MvPolynomial Bool ℂ] LocalizedBorelLoopCohomology F ℂ :=
    Algebra.TensorProduct.includeRight
  let good (q : BorelLoopCohomologyRing F ℂ) :=
    ∃ g, CenterInverseLambdaExpansion F (ι q) g ∧
      ∀ k l : ℤ, (g.coeff (-l)).coeff k =
        (Polynomial.toLaurent (E.symm (if 0 ≤ k then q.coeff k.toNat else 0))).coeff l
  have add (q w) (hq : good q) (hw : good w) : good (q+w) := by
    obtain ⟨g, hg, hg'⟩ := hq
    obtain ⟨f, hf, hf'⟩ := hw
    refine ⟨g+f, ?_, fun k l => ?_⟩
    · rw [map_add]
      simpa only [one_smul] using centerInverseLambdaExpansion_add_smul F _ _ _ _ 1 hg hf
    · rw [HahnSeries.coeff_add]
      change (g.coeff (-l)).coeff k + (f.coeff (-l)).coeff k = _
      rw [hg', hf', Polynomial.coeff_add]
      split
      · rw [map_add, map_add]; rfl
      · simp
  have mono (j n : ℕ) (a : OrdinaryCohomologyRing F ℂ) :
      good (Polynomial.monomial j (E (Polynomial.monomial n a))) := by
    have hι : ι (Polynomial.monomial j (E (Polynomial.monomial n a))) =
        algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (MvPolynomial.X false) ^ j * (embedOrdinaryToLocalized F a * localizedLambda F ^ n) := by
      have hc : ι (Polynomial.C (E (Polynomial.C a))) = embedOrdinaryToLocalized F a := by
        have ha : E (Polynomial.C a) = ordinaryToBorelCohomology F (fun _ _ => rfl) a :=
          (borelTrivialActionPolynomialEquiv_spec F (fun _ _ => rfl)).1 a
        rw [ha, embedOrdinaryToLocalized_spec.1]
        exact ((trivialActionLocalizedHom_spec F (fun _ _ => rfl)).1 1 a).symm
      have hx : ι (Polynomial.C (E Polynomial.X)) = localizedLambda F := by
        have hx' : E Polynomial.X = borelLambda F ℂ :=
          (borelTrivialActionPolynomialEquiv_spec F (fun _ _ => rfl)).2
        rw [hx', localizedLambda_def, ← ι.commutes, borelLoopAlgebra_algebraMap_X_true]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.X_pow_mul, map_mul, map_pow,
        ← borelLoopAlgebra_algebraMap_X_false F, ι.commutes,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
        map_pow, hc, hx]
    let G :
      LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.C a)
    refine ⟨HahnSeries.C (LaurentPolynomial.T j) * G, ?_, fun k l => ?_⟩
    · rw [hι, ← (fixedDivisorBorelLaurentEvaluation_spec F).2.2 j]
      refine centerInverseLambdaExpansion_laurent_mul F _ _ _ _ ?_
        (centerInverseLambdaExpansion_monomial F a n)
      intro l
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_single,
        LaurentPolynomial.T_mul, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hj : k = (j : ℤ)
      · subst k
        rw [ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, ite_eq_left rfl,
          E.symm_apply_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.toLaurent_C, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one,
          LaurentPolynomial.coeff_C_mul_T]
        split
        · rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_left rfl, ite_eq_left (by omega)]
        · rw [zero_mul, ite_eq_right (by omega)]
          rfl
      · have hz : (if 0 ≤ k then (if j = k.toNat then E (Polynomial.monomial n a) else 0)
            else 0) = 0 := by split_ifs <;> first | rfl | omega
        rw [hz, map_zero, map_zero]
        split
        · rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_right (by omega)]
          rfl
        · rw [zero_mul]; rfl
  have hp : good p := by
    clear he e
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact add p q hp hq
    | monomial j b =>
      obtain ⟨w, rfl⟩ := E.surjective b
      induction w using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add]; exact add _ _ hp hq
      | monomial n a => exact mono j n a
  obtain ⟨g, hg, eq⟩ := hp
  rw [centerInverseLambdaExpansion_unique F _ _ _ he hg]
  exact eq

end HodgeAtoms
