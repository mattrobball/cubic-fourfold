module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api

public section

namespace HodgeAtoms

/-- An ordinary class, viewed as a constant loop, has itself as regular Kirwan value at every
point. -/
@[blueprint "regular_fixed_divisor_kirwan_value_ordinary"]
theorem regularFixedDivisorKirwanValue_ordinary (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (point : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (a : OrdinaryCohomologyRing F ℂ),
      RegularFixedDivisorKirwanValue F point (embedOrdinaryToLocalized F a)
        (LaurentPolynomial.C a) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro point a
  refine (regularFixedDivisorKirwanValue_def F point _ _).mpr
    ⟨1, Polynomial.C (LaurentPolynomial.C a), ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.map_one, Polynomial.eval₂_one]
    exact isUnit_one
  · rw [Polynomial.map_one, Polynomial.eval_one]
    exact isUnit_one
  · rw [Polynomial.map_one, Polynomial.eval₂_one, one_mul, Polynomial.eval₂_C]
    exact ((fixedDivisorBorelLaurentEvaluation_spec F).1 a).symm
  · rw [Polynomial.map_one, Polynomial.eval_one, one_mul, Polynomial.eval_C]

end HodgeAtoms
