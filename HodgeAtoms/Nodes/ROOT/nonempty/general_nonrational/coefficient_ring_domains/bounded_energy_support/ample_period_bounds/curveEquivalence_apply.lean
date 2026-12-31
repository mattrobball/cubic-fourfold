module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.support_finite

public section

open AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- The basis coordinates of a one-cycle on a compact scheme: the coordinate at the height-one
point `x` is the coefficient of the cycle at `x`. -/
theorem HodgeAtoms.curveEquivalence_apply {Y : Scheme} [CompactSpace Y] (Z : oneCycleGroup Y)
    (x : {y : Y // Order.height y = 1}) : curveEquivalence Y Z x = Z.1 x.1 := by
  classical
  set g := curveEquivalence Y Z with hgdef
  have hsum : g = ∑ a ∈ g.support, g a • Finsupp.single a (1 : ℤ) := by
    ext y
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hy : y ∈ g.support
    · rw [Finset.sum_eq_single y]
      · simp [hy]
      · intro a _ hay; simp [hay]
      · intro hnot; exact absurd hy hnot
    · rw [Finset.sum_eq_zero]
      · simp [Finsupp.notMem_support_iff.mp hy]
      · intro a ha
        have hne : y ≠ a := fun h => hy (h ▸ ha)
        rw [if_neg (Ne.symm hne)]
  have hback : (curveEquivalence Y).symm g = Z := by
    rw [hgdef, LinearEquiv.symm_apply_apply]
  have hval : ((curveEquivalence Y).symm g).1 x.1 = g x := by
    let ev : oneCycleGroup Y →+ ℤ :=
      { toFun := fun z => z.1 x.1, map_zero' := by simp, map_add' := fun a b => by simp }
    have h1 : (curveEquivalence Y).symm g =
        ∑ a ∈ g.support, g a • (curveEquivalence Y).symm (Finsupp.single a 1) := by
      have hh := congrArg (fun h : {x : Y // Order.height x = 1} →₀ ℤ => (curveEquivalence Y).symm h) hsum
      rw [map_sum] at hh
      rw [hh]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul]
    change ev ((curveEquivalence Y).symm g) = g x
    have h2 : ev ((curveEquivalence Y).symm g) =
        ∑ a ∈ g.support, g a * (((curveEquivalence Y).symm (Finsupp.single a 1)).1 x.1) := by
      rw [h1, map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_zsmul, smul_eq_mul]
      rfl
    rw [h2]
    have hsingle : ∀ a : {y : Y // Order.height y = 1},
        ((curveEquivalence Y).symm (Finsupp.single a 1)).1 x.1 =
          if x.1 = a.1 then (1 : ℤ) else 0 := by
      intro a
      rw [curveEquivalence_symm_single_apply Y a]
      simp [Function.locallyFinsuppWithin.single_apply]
    simp only [hsingle, mul_ite, mul_one, mul_zero]
    change (∑ a ∈ g.support, if x.1 = a.1 then g a else 0) = g x
    by_cases hx : x ∈ g.support
    · rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        have hne : x.1 ≠ a.1 := fun h => hax (Subtype.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd hx hnot
    · rw [Finset.sum_eq_zero]
      · simp only [Finsupp.notMem_support_iff.mp hx]
      · intro a ha
        have hne : x.1 ≠ a.1 := fun h => hx ((Subtype.ext h.symm) ▸ ha)
        simp [hne]
  rw [hback] at hval
  exact hval.symm

end
