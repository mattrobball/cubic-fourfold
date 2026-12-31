module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

open AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-! The definition uses only a Noetherian scheme `C` (for a genus-zero stable map, its nodal source
curve) and a morphism `f : C ⟶ Y`. No landed Lean notion of stable map exists, so these are taken
as explicit parameters; properness, the `ℂ`-structure and smoothness of `Y` are not used. -/

open scoped Classical in
/-- The fundamental dimension-one cycle `[C]_1` of a Noetherian scheme: coefficient one at the
generic point of each one-dimensional irreducible component, zero elsewhere. `Order.height x` is
the dimension of the closure of `x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamental_cycle"]
noncomputable def fundamentalCycle (C : Scheme) [IsNoetherian C] : AlgebraicCycle C ℤ where
  toFun x := if closure {x} ∈ irreducibleComponents C ∧ Order.height x = 1 then 1 else 0
  supportWithinDomain' := by simp
  supportLocallyFiniteWithinDomain' _ _ := by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    have hfin : {x : C | closure {x} ∈ irreducibleComponents C}.Finite :=
      Set.Finite.preimage (fun x _ y _ hxy => (inseparable_iff_closure_eq.mpr hxy).eq)
        NoetherianSpace.finite_irreducibleComponents
    refine hfin.subset ?_
    intro x hx
    by_contra h
    have h' : ¬ closure {x} ∈ irreducibleComponents C := h
    exact hx.2 (by simp [h'])

/-- The image cycle `f_*[C]` of `f : C ⟶ Y`: Mathlib's `AlgebraicCycle.map f` applied to `[C]_1`,
with source and target weights the dimensions of closures of points (`Order.height`), as an element
of the group of one-cycles of `Y`. Its coefficients vanish off the height-one points because the
weight `mapCoeff` requires source and image dimensions to agree, so this is the restriction to the
dimension-one part. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle"]
noncomputable def imageCycle {C Y : Scheme} [IsNoetherian C] (f : C ⟶ Y) : oneCycleGroup Y :=
  ⟨AlgebraicCycle.map f (fun x : C => Order.height x) (fun y : Y => Order.height y)
      (fundamentalCycle C), by
    intro y hy
    classical
    have hy' : ∑ᶠ x ∈ f ⁻¹' {y}, fundamentalCycle C x *
        (AlgebraicCycle.mapCoeff f (fun x : C => Order.height x) (fun y : Y => Order.height y) x
          : ℤ) ≠ 0 := hy
    obtain ⟨x, (hxy : f x = y), hx⟩ := exists_ne_zero_of_finsum_mem_ne_zero hy'
    have h1 : fundamentalCycle C x ≠ 0 := left_ne_zero_of_mul hx
    have h2 : (AlgebraicCycle.mapCoeff f (fun x : C => Order.height x)
        (fun y : Y => Order.height y) x : ℤ) ≠ 0 := right_ne_zero_of_mul hx
    have h1' : Order.height x = 1 := by
      by_contra h
      apply h1
      simp [fundamentalCycle, h]
    have h2' : Order.height x = Order.height (f x) := by
      by_contra h
      apply h2
      simp [AlgebraicCycle.mapCoeff, h]
    rw [← hxy, ← h2', h1']⟩


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
