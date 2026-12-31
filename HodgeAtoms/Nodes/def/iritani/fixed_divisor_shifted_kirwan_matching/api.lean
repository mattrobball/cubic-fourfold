module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Unfolding equivalence for `FixedDivisorShiftedKirwanMatching`. -/
theorem fixedDivisorShiftedKirwanMatching_iff (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    let B := LocalizedBorelLoopCohomology F ℂ
    ∀ (exceptional : Option {d : Subalgebra.center ℂ A // IsNilpotent d}) (normal : ℤ → B) (f : B),
      FixedDivisorShiftedKirwanMatching F exceptional normal f ↔
        let ev := fixedDivisorBorelLaurentEvaluation F
        let D : Option (Subalgebra.center ℂ A) := exceptional.map Subtype.val
        let denominator (k : ℕ+) := if D.isNone then -normal k.val else normal k.val
        FixedDivisorBorelPartialFractions F denominator f ∧
        ∃ factor : ℤ → (Subring.center B)ˣ,
          (∀ c, (factor c).val.val = normal c) ∧
          ∀ (p : Polynomial A) (a : ℕ+ →₀ A), (∀ k ∈ a.support, IsUnit (denominator k)) →
            f = p.sum (fun i b => ev b * localizedLambda F ^ i) +
              a.sum (fun k b => ev b * Ring.inverse (denominator k)) →
            FixedDivisorNormalizedExpansionAgreement F exceptional p a ∧
            ∀ (n : ℤ) (value : A),
              let j := if D.isNone then -n else n
              let shifted := (iritaniChernMultiplier (R := Subring.center B) factor n).1.1 *
                localizedBorelTranslate F (fun _ _ => rfl) (-j) f
              RegularFixedDivisorKirwanValue F (D.getD 0) shifted value ↔
                value = fixedDivisorOrdinaryDiscreteMode F D p a n := by
  intro _ _ exceptional normal f
  unfold FixedDivisorShiftedKirwanMatching
  exact Iff.rfl

end HodgeAtoms
