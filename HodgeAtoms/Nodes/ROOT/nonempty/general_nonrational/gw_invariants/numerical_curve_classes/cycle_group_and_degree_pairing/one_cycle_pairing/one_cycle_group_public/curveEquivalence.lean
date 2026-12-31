module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.support_finite

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open AlgebraicGeometry

variable (Y : Scheme)

/-! `Order.height x = 1` says that the irreducible closed subset whose generic point is `x` has
dimension one. Such points are the curve indices in Mathlib's generic-point presentation of
algebraic cycles. -/



/-- Coordinates by the generic points of integral closed curves. The inverse sends the basis
vector at `x` to the cycle with coefficient one at `x` and zero elsewhere. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curve_equivalence"]
noncomputable def curveEquivalence [CompactSpace Y] :
    oneCycleGroup Y ≃ₗ[ℤ] ({x : Y // Order.height x = 1} →₀ ℤ) := by
  classical
  let ι := {x : Y // Order.height x = 1}
  let b : ι → ℤ →ₗ[ℤ] oneCycleGroup Y := fun x =>
    { toFun := fun n => ⟨Function.locallyFinsuppWithin.single x.1 n, by
          intro y hy
          by_cases h : y = x.1
          · simpa [Function.locallyFinsuppWithin.single_apply, h] using x.2
          · simp [Function.locallyFinsuppWithin.single_apply, h] at hy⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        ext y
        by_cases h : y = x.1 <;>
        simp [Function.locallyFinsuppWithin.single_apply, h]
      map_smul' := by
        intro a n
        apply Subtype.ext
        ext y
        by_cases h : y = x.1 <;>
        simp [Function.locallyFinsuppWithin.single_apply, h] }
  let L : (ι →₀ ℤ) →ₗ[ℤ] oneCycleGroup Y := Finsupp.lsum ℤ b
  have evalPoint (f : ι →₀ ℤ) (y : Y) :
      (L f).1 y = ∑ i ∈ f.support, if y = i.1 then f i else 0 := by
    let ev : oneCycleGroup Y →+ ℤ :=
      { toFun := fun z => z.1 y
        map_zero' := by simp
        map_add' := by intro z w; simp }
    change ev (L f) = ∑ i ∈ f.support, if y = i.1 then f i else 0
    change ev (Finsupp.lsum ℤ b f) = _
    rw [Finsupp.lsum_apply]
    change ev (∑ i ∈ f.support, b i (f i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [ev, b, Function.locallyFinsuppWithin.single_apply]
  have evalCurve (f : ι →₀ ℤ) (x : ι) : (L f).1 x.1 = f x := by
    rw [evalPoint]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i hi hix
      have hne : x.1 ≠ i.1 := by
        intro hxy
        exact hix (Subtype.ext hxy.symm)
      simp [hne]
    · intro hx
      simp [Finsupp.notMem_support_iff.mp hx]
  have hL : Function.Bijective L := by
    constructor
    · intro f g hfg
      apply Finsupp.ext
      intro x
      have hval : (L f).1 x.1 = (L g).1 x.1 :=
        congrArg (fun z : oneCycleGroup Y => z.1 x.1) hfg
      rw [evalCurve f x, evalCurve g x] at hval
      exact hval
    · intro z
      let g : ι → ℤ := fun x => z.1 x.1
      have hs : Function.support g |>.Finite := by
        have hS : z.1.support.Finite := support_finite Y z
        have hpre : ((fun x : ι => x.1) ⁻¹' z.1.support).Finite :=
          Set.Finite.preimage (by
            intro x hx y hy hxy
            exact Subtype.ext hxy) hS
        have heq : Function.support g = (fun x : ι => x.1) ⁻¹' z.1.support := by
          ext x
          simp [g, Function.mem_support]
        rw [heq]
        exact hpre
      let f : ι →₀ ℤ := Finsupp.ofSupportFinite g hs
      refine ⟨f, ?_⟩
      apply Subtype.ext
      ext y
      by_cases hy : Order.height y = 1
      · have hf : f ⟨y, hy⟩ = z.1 y := by simp [f, g, Finsupp.ofSupportFinite_coe]
        have hLf : (L f).1 y = f ⟨y, hy⟩ := evalCurve f ⟨y, hy⟩
        simpa [hf] using hLf
      · have hzy : z.1 y = 0 := by
          by_contra hn
          exact hy (z.2 y hn)
        have hLy : (L f).1 y = 0 := by
          rw [evalPoint]
          apply Finset.sum_eq_zero
          intro i hi
          by_cases h : y = i.1
          · subst y
            exact (hy i.2).elim
          · simp [h]
        simpa [hzy] using hLy
  exact (LinearEquiv.ofBijective L hL).symm

/-- The basis one-cycle at a height-one point has coefficient one at that point and
zero elsewhere. -/
theorem curveEquivalence_symm_single_apply [CompactSpace Y] [DecidableEq Y]
    (a : {y : Y // Order.height y = 1}) :
    ((curveEquivalence Y).symm (Finsupp.single a 1)).1 =
      Function.locallyFinsuppWithin.single a.1 1 := by
  classical
  let b : {y : Y // Order.height y = 1} → ℤ →ₗ[ℤ] oneCycleGroup Y := fun x =>
    { toFun := fun n => ⟨Function.locallyFinsuppWithin.single x.1 n, by
        intro y hy
        by_cases h : y = x.1
        · simpa [Function.locallyFinsuppWithin.single_apply, h] using x.2
        · simp [Function.locallyFinsuppWithin.single_apply, h] at hy⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        ext y
        by_cases h : y = x.1 <;>
        simp [Function.locallyFinsuppWithin.single_apply, h]
      map_smul' := by
        intro a n
        apply Subtype.ext
        ext y
        by_cases h : y = x.1 <;>
        simp [Function.locallyFinsuppWithin.single_apply, h] }
  let L : ({y : Y // Order.height y = 1} →₀ ℤ) →ₗ[ℤ] oneCycleGroup Y :=
    Finsupp.lsum ℤ b
  have heq : ∀ f : {y : Y // Order.height y = 1} →₀ ℤ,
      (curveEquivalence Y).symm f = L f := by
    intro f
    show (Finsupp.lsum ℤ _) f = (Finsupp.lsum ℤ b) f
    congr 1
    congr 1
    funext x
    ext n
    by_cases h : n = x.1 <;> simp [b, Function.locallyFinsuppWithin.single_apply, h]
  have evalPoint (f : {y : Y // Order.height y = 1} →₀ ℤ) (y : Y) :
      (L f).1 y = ∑ i ∈ f.support, if y = i.1 then f i else 0 := by
    let ev : oneCycleGroup Y →+ ℤ :=
      { toFun := fun z => z.1 y
        map_zero' := by simp
        map_add' := by intro z w; simp }
    change ev (L f) = ∑ i ∈ f.support, if y = i.1 then f i else 0
    change ev (Finsupp.lsum ℤ b f) = _
    rw [Finsupp.lsum_apply]
    change ev (∑ i ∈ f.support, b i (f i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    show (Function.locallyFinsuppWithin.single i.1 (f i)) y =
      if y = i.1 then f i else 0
    simp [Function.locallyFinsuppWithin.single_apply]
  ext y
  rw [heq, evalPoint]
  simp [Function.locallyFinsuppWithin.single_apply]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
