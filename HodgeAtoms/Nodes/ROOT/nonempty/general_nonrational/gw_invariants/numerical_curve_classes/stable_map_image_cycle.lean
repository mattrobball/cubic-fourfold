module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

open AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-! The definition uses only a Noetherian scheme `C` (for a genus-zero stable map, its nodal source
curve) and a morphism `f : C ⟶ Y`. No landed Lean notion of stable map exists, so these are taken
as explicit parameters; properness, the `ℂ`-structure and smoothness of `Y` are not used. -/



/-- Coefficient formula: the coefficient of `f_*[C]` at `y` is the sum, over the generic points `x`
of one-dimensional irreducible components of `C` with `f x = y` whose image is again one-dimensional
(the non-contracted components), of the residue degree `[κ(x) : κ(y)]`. Contracted components
(image of dimension zero) contribute nothing, and coefficients at points of other heights vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.coefficient_formula"]
theorem imageCycle_apply {C Y : Scheme} [IsNoetherian C] (f : C ⟶ Y) (y : Y) :
    (imageCycle f).1 y =
      ∑ᶠ x ∈ {x : C | f x = y ∧ closure {x} ∈ irreducibleComponents C ∧ Order.height x = 1 ∧
        Order.height (f x) = 1}, (f.residueDegree x : ℤ) := by
  classical
  change ∑ᶠ x ∈ f ⁻¹' {y}, fundamentalCycle C x *
      (AlgebraicCycle.mapCoeff f (fun x : C => Order.height x) (fun y : Y => Order.height y) x
        : ℤ) = _
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun x => ?_
  by_cases hxy : f x = y
  · subst hxy
    by_cases hc : closure {x} ∈ irreducibleComponents C
    · by_cases h1 : Order.height x = 1
      · by_cases h2 : Order.height (f x) = 1
        · simp [Set.indicator, fundamentalCycle, AlgebraicCycle.mapCoeff, hc, h1, h2]
        · have h2' : ¬ 1 = Order.height (f x) := fun h => h2 h.symm
          simp [Set.indicator, fundamentalCycle, AlgebraicCycle.mapCoeff, hc, h1, h2, h2']
      · simp [Set.indicator, fundamentalCycle, hc, h1]
    · simp [Set.indicator, fundamentalCycle, hc]
  · simp [Set.indicator, hxy]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
