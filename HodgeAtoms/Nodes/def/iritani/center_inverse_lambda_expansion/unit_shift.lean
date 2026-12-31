module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.ring_mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.unit_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.translation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique

public section

namespace HodgeAtoms

/-- One step of the shift on the centre. If `y'` is `λ / (Euler class of the normal bundle at index
`1`)` times the translate of `y` by one step, then the centre Gaussians of the expansion of `y'`
are those of the expansion of `y`, moved by `r - 1`. -/
@[blueprint "center_inverse_lambda_expansion.unit_shift"]
theorem centerInverseLambdaExpansion_unitShift (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (r : ℕ) (hr : 2 ≤ r) (c : Fin (r + 1) → OrdinaryCohomologyRing F ℂ) (_ : c 0 = 1)
      (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (_ : ∀ i, (ch i).val = LaurentPolynomial.C (c i.succ))
      (y y' : LocalizedBorelLoopCohomology F ℂ)
      (_ : masterNormalFactorZNeg F r c 1 * y' =
        localizedLambda F * localizedBorelTranslate F (fun _ _ => rfl) 1 y)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (_ : CenterInverseLambdaExpansion F y e),
      ∃ e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F y' e' ∧ ∀ (j : Fin (r - 1)) (m : ℤ),
          (cohomologicalCenterChernGaussian F r hr j ch e').coeff (m + ((r : ℤ) - 1)) =
            (cohomologicalCenterChernGaussian F r hr j ch e).coeff m := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro r hr c hc ch hch y y' hy e he
  obtain ⟨e', he'⟩ := exists_centerInverseLambdaExpansion F y'
  obtain ⟨τ, hτ, -⟩ := exists_laurentTranslation
    (LaurentPolynomial.T 1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
    fun a => (LaurentPolynomial.commute_T 1 a).eq
  have ht : CenterInverseLambdaExpansion F (localizedBorelTranslate F (fun _ _ => rfl) 1 y) (τ e) :=
    centerInverseLambdaExpansion_translate F y e (τ e) (hτ e) he
  have hl : CenterInverseLambdaExpansion F
      (localizedLambda F * localizedBorelTranslate F (fun _ _ => rfl) 1 y)
      (HahnSeries.single (-1) 1 * τ e) :=
    centerInverseLambdaExpansion_lambda_mul F _ (τ e) _ (fun n => by
      rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]) ht
  have hz : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) = localizedZ F := by
    refine ((fixedDivisorBorelLaurentEvaluation_spec F).2.2 1).trans ?_
    rw [pow_one, localizedZ_def]
  have hfac : (-(localizedLambda F) + ((1 : ℤ) : ℂ) • localizedZ F) =
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) - localizedLambda F := by
    rw [hz, Int.cast_one, one_smul, neg_add_eq_sub]
  have hneg : masterNormalFactorZNeg F r c 1 =
      (fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) - localizedLambda F) ^ r +
        ∑ i : Fin r, fixedDivisorBorelLaurentEvaluation F (ch i).val *
          (fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) - localizedLambda F) ^
            (r - 1 - i.val) := by
    refine (embedOrdinaryToLocalized_spec.2.1 F r c 1).trans ?_
    rw [hfac, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [hc, map_one, one_mul]
      rfl
    · rw [hch, (fixedDivisorBorelLaurentEvaluation_spec F).1, Fin.val_succ,
        show r - (i.val + 1) = r - 1 - i.val by omega]
  have hd := centerInverseLambdaExpansion_denominator_mul F r (LaurentPolynomial.T 1)
    (fun i => (ch i).val) y' e' he'
  rw [← hneg, hy] at hd
  exact ⟨e', he', fun j m => cohomologicalCenterChernGaussian_unitShift F r hr j ch e (τ e) e'
    (hτ e) (centerInverseLambdaExpansion_unique F _ _ _ hd hl) m⟩

end HodgeAtoms
