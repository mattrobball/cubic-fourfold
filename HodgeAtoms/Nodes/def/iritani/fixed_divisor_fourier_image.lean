module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.Nagata
public import TauCeti.RingTheory.RegularLocalRing.Basic

public noncomputable section

open CategoryTheory
namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Sum the actual regular Kirwan values after translation and the finite
normal product. The shift of the numerical lattice is part of each mode. -/
@[blueprint "fixed_divisor_fourier_image"]
def FixedDivisorFourierImage (F : Type) [TopologicalSpace F]
    {D L M : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    Subalgebra.center ℂ A → (ℤ → B) → (D → M → B) →
      (L → M → ℤ → OrdinaryCohomologyRing F ℂ) → Prop := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  let B := LocalizedBorelLoopCohomology F ℂ
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  exact fun point normal f out => ∃ (units : ℤ → (Subring.center B)ˣ) (mode : D → M → ℤ → A),
    (∀ c, (units c).val.val = normal c) ∧
    (∀ d m k, RegularFixedDivisorKirwanValue F point
      ((iritaniChernMultiplier (R := Subring.center B) units (if base then -k else k)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-k) (f d m)) (mode d m k)) ∧
    ∀ l m n,
      let term (u : D × ℤ) := if coord u.1 + u.2 • step = l then
        (mode u.1 m u.2).coeff n else 0
      (Function.support term).Finite ∧ out l m n = ∑ᶠ u, term u

end HodgeAtoms
