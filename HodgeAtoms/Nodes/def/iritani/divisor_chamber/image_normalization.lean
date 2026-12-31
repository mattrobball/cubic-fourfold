module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.image_mode
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.mode_normalization

public section
open CategoryTheory
namespace HodgeAtoms

open scoped Classical in
/-- Remove the string exponential from a supported fixed-divisor image. The sign of
the shift accounts for the character of the normal line. -/
theorem fixedDivisorFourierImage_normalized (F : Type) [TopologicalSpace F]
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
      let s := if P.isNone then -step else step
      FixedDivisorFourierImage F coord step P.isNone (P.getD 0) normal f out →
      (∀ d m, FixedDivisorShiftedKirwanMatching F E normal (f d m)) →
      ∀ C : AddSubmonoid L, s ∈ C → (∀ l, l ∉ C → ∀ m z, out l m z = 0) →
      ∃ (p : D → M → Polynomial A) (a : D → M → ℕ+ →₀ A) (v : L → M → A),
        (∀ d m, FixedDivisorBorelPartialFractionPresentation F den (f d m) (p d m) (a d m)) ∧
        (∀ d m (n : ℤ), v (coord d + n • s) m =
          (divisorTransformNLP (P.elim 0 (fun e => e.val))
            (match P with | none => (p d m).comp (-Polynomial.X) | some _ => p d m)
            (match P with | none => -a d m | some _ => a d m)).coeff (-n)) ∧
        (∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • s = l) → ∀ m, v l m = 0) ∧
        (∀ l, l ∉ C → ∀ m, v l m = 0) ∧
        ∀ l m z, let term := fun i : ℕ => ((i.factorial : ℂ)⁻¹) •
          (v (l - i • s) m).coeff (z + i)
        (Function.support term).Finite ∧ out l m z = ∑ᶠ i, term i := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A E normal f out P den s hi hm C hs hout
  let sign (n : ℤ) := if P.isNone then -n else n
  have inv (n : ℤ) : sign (sign n) = n := by
    dsimp only [sign]
    cases P.isNone <;> simp
  have he (n : ℤ) : n • s = sign n • step := by
    dsimp only [sign, s]
    cases P.isNone <;> simp
  have hinj' : Function.Injective (fun u : D × ℤ => coord u.1 + u.2 • s) := by
    rintro ⟨d,n⟩ ⟨d',n'⟩ h
    change coord d + n • s = coord d' + n' • s at h
    rw [he, he] at h
    have hpair : (d, sign n) = (d', sign n') := hinj h
    simpa only [inv] using congrArg (fun u : D × ℤ => (u.1, sign u.2)) hpair
  have hex (d : D) (m : M) : ∃ p a,
      FixedDivisorBorelPartialFractionPresentation F den (f d m) p a :=
    fixedDivisorBorelPartialFractions_exists F _ _
      ((fixedDivisorShiftedKirwanMatching_iff F E normal _).mp (hm d m)).1
  choose p a ha using hex
  let q (d : D) (m : M) := divisorTransformNLP (P.elim 0 (fun e => e.val))
    (P.elim ((p d m).comp (-Polynomial.X)) (fun _ => p d m))
    (P.elim (-a d m) (fun _ => a d m))
  have hon (d : D) (m : M) (n z : ℤ) :
      out (coord d + n • s) m z = (divisorModeSum F (q d m) n).coeff z := by
    rw [he]
    rw [fixedDivisorFourierImage_eq_divisorModeSum F coord step hinj E normal f out hi
      d m (hm d m) _ _ (ha d m) (sign n) z]
    dsimp only [q, sign, P]
    cases E <;> simp
  have hoff (l : L) (hl : ¬∃ u : D × ℤ, coord u.1 + u.2 • s = l) (m : M) (z : ℤ) :
      out l m z = 0 := by
    obtain ⟨_, _, _, _, hsum⟩ :=
      (fixedDivisorFourierImage_def F coord step P.isNone (P.getD 0) normal f out).mp hi
    rw [(hsum l m z).2]
    apply finsum_eq_zero_of_forall_eq_zero
    intro u
    apply ite_eq_right
    intro hu
    exact hl ⟨(u.1, sign u.2), by rw [he, inv]; exact hu⟩
  obtain ⟨v, hv⟩ := divisorModeSum_normalized F coord s hinj' C hs q out hon hoff hout
  refine ⟨p, a, v, ha, ?_, hv.2⟩
  intro d m n
  rw [hv.1]
  dsimp only [q]
  cases P <;> rfl

end HodgeAtoms
