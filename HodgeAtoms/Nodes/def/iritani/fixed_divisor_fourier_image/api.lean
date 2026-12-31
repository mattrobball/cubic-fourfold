module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Unfold `FixedDivisorFourierImage` into the normal units, regular mode Kirwan values, and
finitely supported mode summation formula. -/
theorem fixedDivisorFourierImage_def (F : Type) [TopologicalSpace F]
    {D L M : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) (normal : ℤ → B) (f : D → M → B)
      (out : L → M → ℤ → OrdinaryCohomologyRing F ℂ),
      FixedDivisorFourierImage F coord step base point normal f out ↔
        ∃ (units : ℤ → (Subring.center B)ˣ) (mode : D → M → ℤ → A),
          (∀ c, (units c).val.val = normal c) ∧
          (∀ d m k, RegularFixedDivisorKirwanValue F point
            ((iritaniChernMultiplier (R := Subring.center B) units (if base then -k else k)).1.1 *
              localizedBorelTranslate F (fun _ _ => rfl) (-k) (f d m)) (mode d m k)) ∧
          ∀ l m n,
            let term (u : D × ℤ) := if coord u.1 + u.2 • step = l then
              (mode u.1 m u.2).coeff n else 0
            (Function.support term).Finite ∧ out l m n = ∑ᶠ u, term u := by
  dsimp only
  intro point normal f out
  rfl

end HodgeAtoms
