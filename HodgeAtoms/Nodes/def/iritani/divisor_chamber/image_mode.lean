module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api

public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform

public section
open CategoryTheory
namespace HodgeAtoms

open scoped Classical in
/-- At the exponent of a given curve and mode the Fourier image is the mode sum of the
normalized Laurent polynomial of any partial fraction presentation. -/
theorem fixedDivisorFourierImage_eq_divisorModeSum (F : Type) [TopologicalSpace F]
    {D L M : Type} [AddCommGroup L] (coord : D → L) (step : L)
    (hinj : Function.Injective (fun u : D × ℤ => coord u.1 + u.2 • step)) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (E : Option {d : Subalgebra.center ℂ A // IsNilpotent d}) (normal : ℤ → B)
      (f : D → M → B) (out : L → M → ℤ → OrdinaryCohomologyRing F ℂ),
      let P := E.map Subtype.val
      let den (j : ℕ+) := if P.isNone then -normal j.val else normal j.val
      FixedDivisorFourierImage F coord step P.isNone (P.getD 0) normal f out →
      ∀ d m, FixedDivisorShiftedKirwanMatching F E normal (f d m) →
      ∀ p a, FixedDivisorBorelPartialFractionPresentation F den (f d m) p a →
      ∀ k z : ℤ, out (coord d + k • step) m z =
        (divisorModeSum F
          (divisorTransformNLP (P.elim 0 (fun e => e.val))
            (match P with | none => p.comp (-Polynomial.X) | some _ => p)
            (match P with | none => -a | some _ => a))
          (if P.isNone then -k else k)).coeff z := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A E normal f out P den hi d m h p a ha k z
  obtain ⟨units, mode, hu, hmode, hs⟩ :=
    (fixedDivisorFourierImage_def F coord step P.isNone (P.getD 0) normal f out).mp hi
  obtain ⟨_, u, hu', hm⟩ := (fixedDivisorShiftedKirwanMatching_iff F E normal _).mp h
  have he : u = units := funext fun c => Units.ext (Subtype.ext ((hu' c).trans (hu c).symm))
  subst u
  rw [fixedDivisorBorelPartialFractionPresentation_def] at ha
  let n := if P.isNone then -k else k
  have hj : (if P.isNone then -n else n) = k := by
    dsimp only [n]
    cases hP : P.isNone <;> simp
  have hv := (hm p a ha.1 ha.2).2 n (mode d m k)
  dsimp only at hv
  rw [show (if (E.map Subtype.val).isNone then -n else n) = k from hj] at hv
  have heq : mode d m k = fixedDivisorOrdinaryDiscreteMode F P p a n :=
    hv.mp (hmode d m k)
  rw [discreteMode_eq_nlp] at heq
  rw [(hs (coord d + k • step) m z).2, finsum_eq_single _ (d, k)]
  · simp only [↓reduceIte]
    exact congrArg (fun v : A => v.coeff z) heq
  · intro u hne
    exact if_neg (fun h => hne (hinj h))

end HodgeAtoms
