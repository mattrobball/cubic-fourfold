module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul

public section

namespace HodgeAtoms

/-- A relation between two rings which holds for `a * y - l * y` holds for `(a - l) * y`. -/
private theorem relation_sub_mul {B G : Type*} [Ring B] [Ring G] (P : B → G → Prop)
    (a l u : B) (a' l' u' : G) (y : B) (g : G) (hu : u = -1) (hu' : u' = -1)
    (h : P (a * y + u * (l * y)) (a' * g + u' * (l' * g))) :
    P ((a - l) * y) ((a' - l') * g) := by
  subst hu hu'
  rwa [neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul] at h

/-- Multiplying a class by the value of `(a - λ) ^ r + ∑ bᵢ (a - λ) ^ (r - 1 - i)` multiplies its
expansion at `1 / λ = 0` by the same polynomial in `λ`. -/
@[blueprint "center_inverse_lambda_expansion.denominator_mul"]
theorem centerInverseLambdaExpansion_denominator_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (r : ℕ) (a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      (b : Fin r → LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      (x : LocalizedBorelLoopCohomology F ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F x e →
      CenterInverseLambdaExpansion F
        (((fixedDivisorBorelLaurentEvaluation F a - localizedLambda F) ^ r + ∑ i : Fin r,
          fixedDivisorBorelLaurentEvaluation F (b i) *
            (fixedDivisorBorelLaurentEvaluation F a - localizedLambda F) ^ (r - 1 - i.val)) * x)
        ((((HahnSeries.C a - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (b i) *
          (HahnSeries.C a - HahnSeries.single (-1) 1) ^ (r - 1 - i.val) :
            LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))) * e) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro r a b x e he
  have hC (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      (y : LocalizedBorelLoopCohomology F ℂ)
      (g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (hg : CenterInverseLambdaExpansion F y g) :
      CenterInverseLambdaExpansion F (fixedDivisorBorelLaurentEvaluation F c * y)
        (HahnSeries.C c * g) :=
    centerInverseLambdaExpansion_laurent_mul F c y g _ (fun n => by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]) hg
  have hl (y : LocalizedBorelLoopCohomology F ℂ)
      (g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (hg : CenterInverseLambdaExpansion F y g) :
      CenterInverseLambdaExpansion F (localizedLambda F * y) (HahnSeries.single (-1) 1 * g) :=
    centerInverseLambdaExpansion_lambda_mul F y g _ (fun n => by
      rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]) hg
  have hadd (y y' : LocalizedBorelLoopCohomology F ℂ)
      (g g' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (hg : CenterInverseLambdaExpansion F y g) (hg' : CenterInverseLambdaExpansion F y' g') :
      CenterInverseLambdaExpansion F (y + y') (g + g') := by
    have h := centerInverseLambdaExpansion_add_smul F y y' g g' 1 hg hg'
    rwa [one_smul, one_smul] at h
  have hstep (y : LocalizedBorelLoopCohomology F ℂ)
      (g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (hg : CenterInverseLambdaExpansion F y g) :
      CenterInverseLambdaExpansion F
        ((fixedDivisorBorelLaurentEvaluation F a - localizedLambda F) * y)
        ((HahnSeries.C a - HahnSeries.single (-1) 1) * g) := by
    have h := hadd _ _ _ _ (hC a y g hg) (hC (-1) _ _ (hl y g hg))
    exact relation_sub_mul (CenterInverseLambdaExpansion F) _ _ _ _ _ _ y g
      ((map_neg (fixedDivisorBorelLaurentEvaluation F) 1).trans (congrArg Neg.neg (map_one _)))
      ((map_neg HahnSeries.C 1).trans (congrArg Neg.neg (map_one _))) h
  have hpow (k : ℕ) : CenterInverseLambdaExpansion F
      ((fixedDivisorBorelLaurentEvaluation F a - localizedLambda F) ^ k * x)
      ((HahnSeries.C a - HahnSeries.single (-1) 1) ^ k * e) := by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mul, one_mul]
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact hstep _ _ ih
  classical
  have hsum (s : Finset (Fin r)) : CenterInverseLambdaExpansion F
      ((fixedDivisorBorelLaurentEvaluation F a - localizedLambda F) ^ r * x + ∑ i ∈ s,
        fixedDivisorBorelLaurentEvaluation F (b i) *
          ((fixedDivisorBorelLaurentEvaluation F a - localizedLambda F) ^ (r - 1 - i.val) * x))
      ((HahnSeries.C a - HahnSeries.single (-1) 1) ^ r * e + ∑ i ∈ s, HahnSeries.C (b i) *
        ((HahnSeries.C a - HahnSeries.single (-1) 1) ^ (r - 1 - i.val) * e)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]; exact hpow r
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_left_comm, add_left_comm (_ * e)]
      exact hadd _ _ _ _ (hC (b i) _ _ (hpow _)) ih
  have h := hsum Finset.univ
  simp only [← mul_assoc] at h
  rwa [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul] at h

end HodgeAtoms
