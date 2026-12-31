module

public import HodgeAtoms.Nodes.«def».chow.stack_chow_group
import all HodgeAtoms.Nodes.«def».chow.stack_chow_group
public import HodgeAtoms.Nodes.«def».chow.stack_ratequiv

public section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

namespace ChowGroup

variable {X : StackInGroupoids.{u}} {n : ℤ}

/-- The additive group of cycles modulo rational equivalence. -/
noncomputable instance instAddCommGroup : AddCommGroup (ChowGroup X n) :=
  inferInstanceAs (AddCommGroup (cyclesOfDimension X n ⧸ RatEquiv X n))

/-- Send a cycle to its class modulo rational equivalence. -/
noncomputable def cycleClass : cyclesOfDimension X n →+ ChowGroup X n :=
  QuotientAddGroup.mk' (RatEquiv X n)

/-- Every Chow class has a cycle representative. -/
theorem cycleClass_surjective :
    Function.Surjective (cycleClass : cyclesOfDimension X n → ChowGroup X n) :=
  QuotientAddGroup.mk'_surjective _

/-- To prove a property of a Chow class, prove it for the class of any cycle. -/
@[elab_as_elim]
theorem induction_on {P : ChowGroup X n → Prop} (x : ChowGroup X n)
    (h : ∀ α : cyclesOfDimension X n, P (cycleClass α)) : P x := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective x
  exact h α

/-- A cycle class is zero exactly when the cycle is rationally equivalent to zero. -/
@[simp]
theorem cycleClass_eq_zero_iff {α : cyclesOfDimension X n} :
    cycleClass α = 0 ↔ α ∈ RatEquiv X n :=
  QuotientAddGroup.eq_zero_iff α

/-- Two cycles have equal classes exactly when their difference is rationally trivial. -/
theorem cycleClass_eq_cycleClass_iff {α β : cyclesOfDimension X n} :
    cycleClass α = cycleClass β ↔ α - β ∈ RatEquiv X n := by
  rw [← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]

/-- The kernel of the cycle-class map is the rational-equivalence subgroup. -/
theorem ker_cycleClass : (cycleClass (X := X) (n := n)).ker = RatEquiv X n :=
  QuotientAddGroup.ker_mk' _

/-- Descend an additive map on cycles that kills the rational-equivalence subgroup. -/
noncomputable def lift {A : Type*} [AddMonoid A] (f : cyclesOfDimension X n →+ A)
    (hf : RatEquiv X n ≤ f.ker) : ChowGroup X n →+ A :=
  QuotientAddGroup.lift (RatEquiv X n) f hf

/-- The descended map evaluates on a cycle class as the original cycle map does. -/
@[simp]
theorem lift_cycleClass {A : Type*} [AddMonoid A] (f : cyclesOfDimension X n →+ A)
    (hf : RatEquiv X n ≤ f.ker) (α : cyclesOfDimension X n) :
    lift f hf (cycleClass α) = f α := by
  exact QuotientAddGroup.lift_mk (RatEquiv X n) hf α

end ChowGroup
end HodgeAtoms.Stack
