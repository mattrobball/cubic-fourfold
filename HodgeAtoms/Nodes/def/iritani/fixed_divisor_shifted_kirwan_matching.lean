module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_ordinary_discrete_mode
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.def.iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.def.iritani.fixed_divisor_normalized_expansion_agreement
public import TauCeti.RingTheory.Nagata
public import TauCeti.RingTheory.RegularLocalRing.Basic
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Geometric matching on one fixed divisor, with its actual finite normal
multiplier and its translation in the equivariant variable. -/
@[blueprint "fixed_divisor_shifted_kirwan_matching"]
def FixedDivisorShiftedKirwanMatching (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    let B := LocalizedBorelLoopCohomology F ℂ
    Option {d : Subalgebra.center ℂ A // IsNilpotent d} → (ℤ → B) → B → Prop := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let B := LocalizedBorelLoopCohomology F ℂ
  let ev := fixedDivisorBorelLaurentEvaluation F
  exact fun exceptional normal f =>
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
            value = fixedDivisorOrdinaryDiscreteMode F D p a n

end HodgeAtoms
