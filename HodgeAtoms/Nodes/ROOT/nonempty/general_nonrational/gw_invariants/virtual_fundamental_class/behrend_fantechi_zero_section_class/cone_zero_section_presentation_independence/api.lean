module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.RationalChowDegreeFamily

public noncomputable section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.RationalChowDegreeFamily

universe u

variable {X : StackInGroupoids.{u}}

/-- Evaluate a rational Chow family at the given degree. -/
instance instCoeFun : CoeFun (RationalChowDegreeFamily X) (fun _ => (k : ℤ) → rationalChowGroup X k) where
  coe z k := z.classes k

/-- The family whose only possibly nonzero class is `c` in degree `k`. -/
def single (k : ℤ) (c : rationalChowGroup X k) : RationalChowDegreeFamily X :=
  { classes := DFinsupp.single k c }

/-- Evaluation in the degree of the single class recovers that class. -/
@[simp]
theorem single_apply_same (k : ℤ) (c : rationalChowGroup X k) : single k c k = c :=
  DFinsupp.single_eq_same

/-- Evaluation in any other degree gives zero. -/
theorem single_apply_ne {j k : ℤ} (h : j ≠ k) (c : rationalChowGroup X k) :
    single k c j = 0 :=
  DFinsupp.single_eq_of_ne h

/-- The finite set of degrees carrying a nonzero class. -/
def support (z : RationalChowDegreeFamily X) : Finset ℤ := by
  classical
  exact z.classes.support

/-- The support records exactly the degrees carrying nonzero classes. -/
@[simp]
theorem mem_support {z : RationalChowDegreeFamily X} {k : ℤ} :
    k ∈ z.support ↔ z k ≠ 0 := by
  classical
  exact DFinsupp.mem_support_iff

/-- A rational Chow family is determined by its class in each degree. -/
@[ext]
theorem ext {z w : RationalChowDegreeFamily X} (h : ∀ k, z k = w k) : z = w := by
  cases z with
  | mk z =>
    cases w with
    | mk w => exact congrArg RationalChowDegreeFamily.mk (DFinsupp.ext h)

end HodgeAtoms.Stack.RationalChowDegreeFamily
