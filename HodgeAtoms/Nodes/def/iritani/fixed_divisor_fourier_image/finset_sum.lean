module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

variable (F : Type) [TopologicalSpace F]

/-- A finite linear combination of fixed-divisor Fourier images is the image of the combination. -/
@[blueprint "fixed_divisor_fourier_image_finset_sum"]
theorem fixedDivisorFourierImage_finset_sum
    {D L M ν : Type} [AddCommGroup L] [Nonempty ν] (coord : D → L) (step : L) (base : Bool)
    (s : Finset ν) (α : ν → ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ {point : Subalgebra.center ℂ A} {normal : ℤ → B} {f : ν → D → M → B}
      {out : ν → L → M → ℤ → OrdinaryCohomologyRing F ℂ},
      (∀ i, FixedDivisorFourierImage F coord step base point normal (f i) (out i)) →
      FixedDivisorFourierImage F coord step base point normal
        (∑ i ∈ s, α i • f i) (∑ i ∈ s, α i • out i) := by
  classical
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal f out h
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ν›
    have h0 := fixedDivisorFourierImage_smul F coord step base 0 (h i)
    rw [Finset.sum_empty, Finset.sum_empty]
    rwa [zero_smul, zero_smul] at h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact fixedDivisorFourierImage_add F coord step base
      (fixedDivisorFourierImage_smul F coord step base (α a) (h a)) ih

end HodgeAtoms
