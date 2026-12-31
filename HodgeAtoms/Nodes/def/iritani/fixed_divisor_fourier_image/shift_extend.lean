module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.shift

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The shift rule for fixed-divisor Fourier images when the shifted family is computed from the
extension by zero of the input to a subgroup of exponents. -/
@[blueprint "fixed_divisor_fourier_image_shift_extend"]
theorem fixedDivisorFourierImage_shift_extend (F : Type) [TopologicalSpace F]
    {D Λ M : Type} [AddCommGroup Λ] {L : AddSubgroup Λ} (inc : D → L) (hinc : Function.Injective inc)
    (step : Λ) (base : Bool) (o : L) (k : ℤ) (δ : Λ) (hδ : o.val + k • step = δ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) (normal : ℤ → B) (units : ℤ → (Subring.center B)ˣ)
      (f : D → M → B) (G v : L → M → B) (out : Λ → M → ℤ → OrdinaryCohomologyRing F ℂ),
      (∀ c, (units c).val.val = normal c) →
      (∀ a c : ℤ, localizedBorelTranslate F (fun _ _ => rfl) a (normal c) =
        normal (c + if base then a else -a)) →
      (∀ d m, G (inc d) m = f d m) →
      (∀ l, l ∉ Set.range inc → ∀ m, G l m = 0) →
      (∀ l m, v l m = (iritaniChernMultiplier (R := Subring.center B) units
        (if base then k else -k)).1.1 *
          localizedBorelTranslate F (fun _ _ => rfl) k (G (l - o) m)) →
      FixedDivisorFourierImage F (fun d => (inc d).val) step base point normal f out →
      FixedDivisorFourierImage F (fun l : L => l.val) step base point normal v
        (fun l m => out (l - δ) m) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal units f G v out hu ht hf h0 hv h
  subst hδ
  refine fixedDivisorFourierImage_shift F (fun d => (inc d).val) (fun l : L => l.val) step o.val base
    (fun d => inc d + o) (fun d d' hd => hinc (add_right_cancel hd)) (fun _ => rfl) k id point normal
    units f v out hu ht (fun d m => ?_) (fun l hl m => ?_) h
  · rw [hv, add_sub_cancel_right, hf]
    rfl
  · rw [hv, h0 _ (fun ⟨d, hd⟩ => hl ⟨d, eq_sub_iff_add_eq.mp hd⟩), map_zero, mul_zero]

end HodgeAtoms
