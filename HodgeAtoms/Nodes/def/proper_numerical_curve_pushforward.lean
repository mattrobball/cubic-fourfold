module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
import Mathlib.Order.Int.ConditionallyCompleteOrder

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

/-- The native dimension-weighted proper cycle map sends a one-cycle to a one-cycle.
This is a proposition about `AlgebraicCycle.map` and the existing one-cycle carrier. -/
@[blueprint "change.06a54e86889ac922c600db4b"]
theorem properCycleMap_support
    {S V W : Scheme} {v : V ⟶ S} {w : W ⟶ S}
    (f : V ⟶ W) [IsProper f]
    (_hbase : f ≫ w = v)
    (z : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V) :
    ∀ y : W, AlgebraicCycle.map f (fun x : V => Order.height x)
      (fun y : W => Order.height y) z.1 y ≠ 0 → Order.height y = 1 := by
  intro y hy
  have h1 : (∑ᶠ x ∈ f.base ⁻¹' {y}, z.1 x *
      (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) x : ℤ)) ≠ 0 := by
    simpa [AlgebraicCycle.map, Function.locallyFinsupp.map] using hy
  obtain ⟨x, hx_mem, hx_ne⟩ := exists_ne_zero_of_finsum_mem_ne_zero h1
  have hzx : z.1 x ≠ 0 := left_ne_zero_of_mul hx_ne
  have hcoeff : (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x)
      (fun y : W => Order.height y) x : ℤ) ≠ 0 := right_ne_zero_of_mul hx_ne
  have hheight_x : Order.height x = 1 := z.2 x hzx
  have hheight_eq : Order.height x = Order.height (f.base x) := by
    by_contra hne
    apply hcoeff
    simp [AlgebraicCycle.mapCoeff, hne]
  have hfy : f.base x = y := by simpa using hx_mem
  rw [← hfy, ← hheight_eq, hheight_x]



end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
