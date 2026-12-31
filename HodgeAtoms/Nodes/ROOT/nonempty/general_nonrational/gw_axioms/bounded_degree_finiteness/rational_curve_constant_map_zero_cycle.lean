module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- The image cycle of a morphism whose one-dimensional components all have zero-dimensional image
vanishes: every coefficient sum in the coefficient formula is empty. -/
@[blueprint "rational_curve_constant_map_zero_cycle"]
theorem rationalCurveConstantMapZeroCycle
    {C Y : Scheme} [IsNoetherian C] (f : C ⟶ Y)
    (h : ∀ x : C, closure {x} ∈ irreducibleComponents C → Order.height x = 1 →
      Order.height (f x) = 0) :
    imageCycle f = 0 := by
  classical
  apply Subtype.ext
  ext y
  show (imageCycle f).1 y = 0
  rw [imageCycle_apply]
  have hempty : {x : C | f x = y ∧ closure {x} ∈ irreducibleComponents C ∧
      Order.height x = 1 ∧ Order.height (f x) = 1} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨hfy, hcomp, h1, h2⟩ := hx
    have h0 := h x hcomp h1
    rw [h0] at h2
    exact zero_ne_one h2
  rw [hempty]
  simp

end HodgeAtoms
