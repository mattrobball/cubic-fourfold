module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
import all HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zeroth tensor power of a Cartesian module is the unit line bundle. -/
theorem stackLineNatPow_zero {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z) :
    stackLineNatPow L 0 = stackFiniteLocallyFree_unit Z := by
  rfl

/-- The `(m + 1)`-st tensor power is the tensor product of the `m`-th power with `L`. -/
theorem stackLineNatPow_succ {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    (m : ℕ) :
    stackLineNatPow L (m + 1) = stackFiniteLocallyFree_tensor (stackLineNatPow L m) L := by
  rfl

/-- Every natural tensor power of a rank-one Cartesian module has rank one everywhere. -/
theorem stackLineNatPow_rank_one {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    (hL : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (m : ℕ) (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackLineNatPow L m).pullback x).rank t = 1 := by
  induction m generalizing x t with
  | zero =>
    rw [stackLineNatPow_zero]
    exact stackFiniteLocallyFree_unit_rank Z x t
  | succ m ih =>
    rw [stackLineNatPow_succ]
    exact stackFiniteLocallyFree_tensor_rank_one (stackLineNatPow L m) L 1 ih hL x t

end HodgeAtoms.Stack
