module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform.api
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.linear_pole
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_polynomial
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import Mathlib.Tactic

public section
namespace HodgeAtoms

/-- Both choices of signed normal coordinate give the inverse-lambda expansion
of the fixed-divisor restriction after the corresponding change of character. -/
theorem lineSignedExpansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (neg : Bool) (E : A) (den : ℕ+ → LocalizedBorelLoopCohomology F ℂ)
      (f : LocalizedBorelLoopCohomology F ℂ) (p : Polynomial A) (a : ℕ+ →₀ A),
      FixedDivisorBorelPartialFractionPresentation F den f p a →
      (∀ k : ℕ+, ∃ c : Subalgebra.center ℂ A,
        den k = localizedLambda F - fixedDivisorBorelLaurentEvaluation F c.val ∧
        E - ((k : ℕ) : A) * LaurentPolynomial.T 1 = if neg then -c.val else c.val) →
      ∃ g : LaurentSeries A, CenterInverseLambdaExpansion F f g ∧
        ∀ j : ℤ, (divisorTransformPartialFractionExpansion E
          (if neg then p.comp (-Polynomial.X) else p) (if neg then -a else a)).coeff j =
          (if neg then (-1 : ℂ) else 1) ^ j • g.coeff j := by
  classical
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro A neg E den f p a h hd
  rw [fixedDivisorBorelPartialFractionPresentation_def] at h
  obtain ⟨hunit,rfl⟩ := h
  let ev := fixedDivisorBorelLaurentEvaluation F
  let b := if neg then -a else a
  have hb : b.support = a.support := by unfold b; split <;> simp
  obtain ⟨g,hg,hp⟩ := centerInverseLambdaExpansion_signedPolynomial F p neg
  have pole (k : ℕ+) : ∃ u : LaurentSeries A, k ∈ a.support →
      CenterInverseLambdaExpansion F (ev (a k) * Ring.inverse (den k)) u ∧
      ∀ j : ℤ, (divisorTransformPoleExpansion E k * HahnSeries.single (0 : ℤ) (b k)).coeff j =
        (if neg then (-1 : ℂ) else 1) ^ j • u.coeff j := by
    by_cases hk : k ∈ a.support
    · obtain ⟨c,hd',he⟩ := hd k
      obtain ⟨v,hv,hc⟩ := centerInverseLambdaExpansion_linearPole F c (hd' ▸ hunit k hk)
      refine ⟨v * HahnSeries.single 0 (a k),fun _ => ⟨?_,?_⟩⟩
      · rw [hd']
        refine centerInverseLambdaExpansion_laurent_mul F (a k) _ v _ ?_ hv
        intro j
        rw [HahnSeries.coeff_mul_single_zero,hc]
        split
        · exact ((show Commute (a k) c.val from
            Subalgebra.mem_center_iff.mp c.property _).pow_right _).symm
        · rw [zero_mul,mul_zero]
      · intro j
        rw [HahnSeries.coeff_mul_single_zero,HahnSeries.coeff_mul_single_zero,
          divisorTransformPoleExpansion_coeff,hc,he]
        by_cases hj : 1 ≤ j
        · rw [ite_eq_left hj,ite_eq_left hj]
          cases neg
          · simp [b]
          · have hn : j = ((j-1).toNat : ℤ) + 1 := by omega
            simp only [b, ite_true, Finsupp.neg_apply]
            rw [show (-1 : ℂ) ^ j = (-1 : ℂ) ^ (j-1).toNat * (-1) by
              conv => lhs; rw [hn, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]]
            have sign {R : Type} [Ring R] [Algebra ℂ R] (x y : R) (n : ℕ) :
                (-x) ^ n * -y = ((-1 : ℂ) ^ n * -1) • (x ^ n * y) := by
              rw [neg_pow]
              rcases Nat.even_or_odd n with h|h
              · simp [h.neg_one_pow]
              · simp [h.neg_one_pow]
            exact sign c.val (a k) _
        · simp only [ite_eq_right hj,zero_mul,smul_zero]
    · exact ⟨0,fun h => (hk h).elim⟩
  choose u hu using pole
  refine ⟨g + ∑ k ∈ a.support, u k,?_,?_⟩
  · have ha := centerInverseLambdaExpansion_finset F a.support
      (fun k => ev (a k) * Ring.inverse (den k)) u (fun k hk => (hu k hk).1)
    simpa only [one_smul, Finsupp.sum] using centerInverseLambdaExpansion_add_smul F _ _ _ _ 1 hg ha
  intro j
  rw [divisorTransformPartialFractionExpansion_def, HahnSeries.coeff_add, hp,
    HahnSeries.coeff_add, smul_add, HahnSeries.coeff_sum, HahnSeries.coeff_sum, Finset.smul_sum, hb]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => (hu k hk).2 j)

end HodgeAtoms
