module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

universe u

namespace HodgeAtoms.SourceMapInjective

/-- Proper pushforward of numerical curve classes sends effective classes to effective classes:
an integral curve goes to a positive multiple of its image curve, or to zero if it is contracted. -/
theorem properPushforward_mem_effective {k : Type u} [Field k] {V W : Scheme.{u}}
    {v : V ⟶ Spec (.of k)} {w : W ⟶ Spec (.of k)} [IsProper v] [IsProper w]
    (f : V ⟶ W) [IsProper f] (hbase : f ≫ w = v) {β}
    (hβ : β ∈ effectiveNumericalCurveClasses v) :
    properNumericalCurvePushforward f hbase β ∈ effectiveNumericalCurveClasses w := by
  classical
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace w
  let push := properNumericalCurvePushforward f hbase
  rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hβ
  change push β ∈ effectiveNumericalCurveClasses w
  induction hβ using AddSubmonoid.closure_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact AddSubmonoid.add_mem _ ha hb
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    have hp : Order.height p.val = 1 := by
      obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp p.property
      have hn' : n = 1 := Int.ofNat.inj hn
      simpa [hn'] using hheight
    let x : {x : V // Order.height x = 1} := ⟨p.val, hp⟩
    have hsingle (U : Scheme.{u}) [CompactSpace U] (a : {x : U // Order.height x = 1}) :
        ((curveEquivalence U).symm (Finsupp.single a 1)).1 =
          Function.locallyFinsuppWithin.single a.1 1 := by
      rw [curveEquivalence, LinearEquiv.symm_symm]
      change (Finsupp.lsum ℤ _ (Finsupp.single a 1) : oneCycleGroup U).1 = _
      rw [Finsupp.lsum_single]
      rfl
    let z := (curveEquivalence V).symm (Finsupp.single x 1)
    let c : ℕ := AlgebraicCycle.mapCoeff f (fun x : V => Order.height x)
      (fun y : W => Order.height y) x.1
    have hz1 : ∀ q, z.1 q = if q = x.1 then 1 else 0 := by
      intro q
      have hz : z.1 = Function.locallyFinsuppWithin.single x.1 1 := hsingle V x
      rw [hz, Function.locallyFinsuppWithin.single_apply]
    have hvalue : ∀ y : W, (AlgebraicCycle.map f (fun x : V => Order.height x)
        (fun y : W => Order.height y) z.1) y = if y = f x.1 then (c : ℤ) else 0 := by
      intro y
      have hmap : (AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1) y =
          ∑ᶠ q ∈ f.base ⁻¹' {y}, z.1 q * (AlgebraicCycle.mapCoeff f
            (fun x : V => Order.height x) (fun y : W => Order.height y) q : ℤ) := by
        simp [AlgebraicCycle.map, Function.locallyFinsupp.map]
      rw [hmap]
      have hg0 : ∀ q, q ≠ x.1 → z.1 q * (AlgebraicCycle.mapCoeff f
          (fun x : V => Order.height x) (fun y : W => Order.height y) q : ℤ) = 0 := by
        intro q hq
        rw [hz1, ite_eq_right hq, zero_mul]
      by_cases hy : y = f x.1
      · rw [ite_eq_left hy, finsum_mem_eq_sum_of_inter_support_eq (t := {x.1}) _ ?_,
          Finset.sum_singleton, hz1, ite_eq_left rfl, one_mul]
        ext q
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Function.mem_support, Finset.coe_singleton]
        constructor
        · rintro ⟨-, hg⟩
          exact ⟨by_contra fun hq => hg (hg0 q hq), hg⟩
        · rintro ⟨rfl, hg⟩
          exact ⟨hy.symm, hg⟩
      · rw [ite_eq_right hy, finsum_mem_eq_sum_of_inter_support_eq (t := ∅) _ ?_,
          Finset.sum_empty]
        ext q
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Function.mem_support, Finset.coe_empty, Set.mem_empty_iff_false, false_and,
          iff_false, not_and, not_not]
        intro hq
        refine hg0 q fun hqx => hy ?_
        rw [← hq, hqx]
    let zW : oneCycleGroup W := ⟨AlgebraicCycle.map f (fun x : V => Order.height x)
      (fun y : W => Order.height y) z.1, properCycleMap_support f hbase z⟩
    let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W, (oneCyclePairing w L).ker
    change QuotientAddGroup.mk' K zW ∈ effectiveNumericalCurveClasses w
    by_cases hc : c = 0
    · have hzW : zW = 0 := by
        apply Subtype.ext
        ext q
        change (AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1) q = 0
        rw [hvalue, hc]
        simp
      rw [hzW, map_zero]
      exact zero_mem _
    · have hheight : Order.height (f x.1) = 1 := by
        refine properCycleMap_support f hbase z (f x.1) ?_
        rw [hvalue, ite_eq_left rfl]
        exact_mod_cast hc
      let y : {y : W // Order.height y = 1} := ⟨f x.1, hheight⟩
      let cy := (curveEquivalence W).symm (Finsupp.single y 1)
      have hzW : zW = c • cy := by
        apply Subtype.ext
        ext q
        change (AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1) q = c • (cy.1 q)
        have hcy : cy.1 = Function.locallyFinsuppWithin.single y.1 1 := hsingle W y
        rw [hvalue, hcy, Function.locallyFinsuppWithin.single_apply]
        by_cases hq : q = f x.1
        · simp [y, hq]
        · simp [y, hq]
      have hmem : QuotientAddGroup.mk' K cy ∈ effectiveNumericalCurveClasses w := by
        rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
        apply AddSubmonoid.subset_closure
        exact ⟨⟨y.1, mem_pointsOfDimension.mpr ⟨1, y.2, rfl⟩⟩, rfl⟩
      rw [hzW, map_nsmul]
      exact AddSubmonoid.nsmul_mem _ hmem c

end HodgeAtoms.SourceMapInjective
