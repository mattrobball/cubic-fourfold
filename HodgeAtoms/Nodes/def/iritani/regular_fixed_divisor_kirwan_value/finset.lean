module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

variable (F : Type) [TopologicalSpace F]

local notation "A[" F "]" => LaurentPolynomial (OrdinaryCohomologyRing F ℂ)

/-- Finite sums of regular Kirwan values at a point are regular Kirwan values of the finite sums. -/
@[blueprint "regular_fixed_divisor_kirwan_value_finset_sum"]
theorem regularFixedDivisorKirwanValue_finset_sum :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (point : Subalgebra.center ℂ A[F]) {ι : Type} (s : Finset ι)
      (v : ι → LocalizedBorelLoopCohomology F ℂ) (w : ι → A[F]),
      (∀ i ∈ s, RegularFixedDivisorKirwanValue F point (v i) (w i)) →
        RegularFixedDivisorKirwanValue F point (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro point ι s v w
  classical
  induction s using Finset.induction with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact regularFixedDivisorKirwanValue_zero F point
  | insert a s ha ih =>
    intro hv
    simp only [Finset.sum_insert ha]
    exact regularFixedDivisorKirwanValue_add F point (hv a (Finset.mem_insert_self a s))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

end HodgeAtoms
