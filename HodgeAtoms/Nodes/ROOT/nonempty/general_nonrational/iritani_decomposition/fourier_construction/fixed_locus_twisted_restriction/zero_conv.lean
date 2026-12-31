module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
namespace HodgeAtoms

/-- Clearing a homogeneous denominator on the inverse-lambda side convolves each diagonal
of the double coefficient array with the scalar coefficients of the denominator. -/
theorem bigJFixed_zero_conv (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (N : ℕ) (s : Finset ℕ) (c : ℕ → ℂ), (∀ j ∈ s, j ≤ N) →
    ∀ (v : LocalizedBorelLoopCohomology F ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F v e →
      ∃ g, CenterInverseLambdaExpansion F
        (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (∑ j ∈ s, MvPolynomial.C (c j) * MvPolynomial.X true ^ (N-j) *
            MvPolynomial.X false ^ j) * v) g ∧
        ∀ (k r : ℤ), (g.coeff (-(r + N - k))).coeff k =
          ∑ j ∈ s, c j • (e.coeff (-(r - (k - j)))).coeff (k - j) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro N s c hs v e he
  let A := algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
  have shift (j m : ℕ) :
      ∃ g, CenterInverseLambdaExpansion F
        (A (MvPolynomial.X true) ^ m * (A (MvPolynomial.X false) ^ j * v)) g ∧
        ∀ l : ℤ, g.coeff l = LaurentPolynomial.T (j : ℤ) * e.coeff (l + m) := by
    induction m with
    | zero =>
      rw [pow_zero, one_mul, ← (fixedDivisorBorelLaurentEvaluation_spec F).2.2 j]
      refine ⟨HahnSeries.C (LaurentPolynomial.T j) * e,
        centerInverseLambdaExpansion_laurent_mul F _ _ _ _ ?_ he, ?_⟩ <;>
        intro l <;> rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul] <;> simp
    | succ m ih =>
      obtain ⟨g, hg, h⟩ := ih
      rw [pow_succ', mul_assoc]
      nth_rw 1 [← localizedLambda_def]
      refine ⟨HahnSeries.single (-1) 1 * g,
        centerInverseLambdaExpansion_lambda_mul F _ _ _ ?_ hg, ?_⟩
      · intro l
        rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
      · intro l
        rw [HahnSeries.coeff_single_mul, one_mul, h, show l - -1 + m = l + (↑(m+1) : ℤ) by omega]
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun k r => by simp⟩
    simpa using centerInverseLambdaExpansion_zero F
  | @insert j s hj ih =>
    obtain ⟨g, hg, h⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    obtain ⟨w, hw, hw'⟩ := shift j (N-j)
    have hjN := hs j (Finset.mem_insert_self _ _)
    refine ⟨g + c j • w, ?_, ?_⟩
    · rw [Finset.sum_insert hj, add_comm, map_add, add_mul, map_mul, map_mul, map_pow, map_pow,
        mul_assoc, mul_assoc, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ), ← Algebra.smul_def (c j)]
      exact centerInverseLambdaExpansion_add_smul F _ _ _ _ (c j) hg hw
    · intro k r
      rw [Finset.sum_insert hj, HahnSeries.coeff_add, HahnSeries.coeff_smul, hw',
        LaurentPolynomial.T_mul, show -(r + N - k) + (↑(N-j) : ℤ) = -(r - (k - j)) by omega]
      change (g.coeff (-(r + N - k))).coeff k + c j •
        (e.coeff (-(r - (k - j))) * LaurentPolynomial.T j).coeff k = _
      rw [h, LaurentPolynomial.coeff_mul_T, add_comm]

end HodgeAtoms
