module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.curveEquivalence_apply
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (curveEquivalence oneCycleGroup)

/-- The class of an effective one-cycle decomposed along the basis of height-one point
generators of the numerical curve quotient. -/
theorem curveCycle_mk_decomp {A : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) [IsProper fA]
    [CompactSpace A] (z : oneCycleGroup A) (hz : ∀ y : A, 0 ≤ z.1 y) :
    QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
      (oneCyclePairing fA L).ker) z =
    ∑ x ∈ (curveEquivalence A z).support,
      (z.1 x.1).toNat •
        QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
          (oneCyclePairing fA L).ker)
          ((curveEquivalence A).symm (Finsupp.single x 1)) := by
  have zsmul_nat : ∀ {G : Type} [AddCommGroup G] (n : ℕ) (a : G),
      ((n : ℤ) • a) = n • a := by
    intro G _ n a
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, add_smul, one_zsmul, ih, succ_nsmul]
  have oneCycle_decomp : ∀ {A : Scheme.{0}} [CompactSpace A] (z : oneCycleGroup A),
      z = ∑ x ∈ (curveEquivalence A z).support,
        (curveEquivalence A z x) • (curveEquivalence A).symm (Finsupp.single x 1) := by
    intro A _ z
    apply (curveEquivalence A).injective
    let f := curveEquivalence A z
    have hsum : f.sum (fun x c => c • Finsupp.single x 1) = f := by
      have h1 : f.sum (fun x c => c • Finsupp.single x 1) = f.sum Finsupp.single := by
        apply Finsupp.sum_congr
        intro x _
        exact Finsupp.smul_single_one x (f x)
      exact h1.trans (Finsupp.sum_single f)
    change f = curveEquivalence A (∑ x ∈ (curveEquivalence A z).support,
      (curveEquivalence A z x) • (curveEquivalence A).symm (Finsupp.single x 1))
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    exact hsum.symm
  have hz_eq : z = ∑ x ∈ (curveEquivalence A z).support,
      (z.1 x.1).toNat • (curveEquivalence A).symm (Finsupp.single x 1) := by
    conv_lhs => rw [oneCycle_decomp z]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcoeff : curveEquivalence A z x = z.1 x.1 := HodgeAtoms.curveEquivalence_apply z x
    rw [hcoeff]
    have hnn : 0 ≤ z.1 x.1 := hz x.1
    have hcast : ((z.1 x.1).toNat : ℤ) = z.1 x.1 := Int.toNat_of_nonneg hnn
    rw [← hcast]
    exact zsmul_nat _ _
  let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
    (oneCyclePairing fA L).ker
  calc
    QuotientAddGroup.mk' K z = QuotientAddGroup.mk' K
        (∑ x ∈ (curveEquivalence A z).support,
          (z.1 x.1).toNat • (curveEquivalence A).symm (Finsupp.single x 1)) := by
            conv_lhs => rw [hz_eq]
    _ = ∑ x ∈ (curveEquivalence A z).support,
          (z.1 x.1).toNat • QuotientAddGroup.mk' K
            ((curveEquivalence A).symm (Finsupp.single x 1)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          exact map_nsmul (QuotientAddGroup.mk' K) _ _

/-- The point-image cycle of a marked map has nonnegative coefficients. -/
theorem markedMapPointImageCycle_nonneg {A : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ))
    [IsProper fA] [CompactSpace A] (n : ℕ)
    (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) (y : A) :
    0 ≤ (markedMapPointImageCycle fA η).1 y := by
  rw [markedMapPointImageCycle_apply]
  apply finsum_nonneg
  intro x
  apply finsum_nonneg
  intro hx
  positivity

/-- The point-image cycle of a marked map lies in the effective numerical curve classes. -/
theorem markedMapPointImageCycle_mem_effective {A : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ))
    [IsProper fA] (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) :
    QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf A,
      (oneCyclePairing fA L).ker) (markedMapPointImageCycle fA η) ∈
      effectiveNumericalCurveClasses fA := by
  letI hComp : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace fA
  let z := markedMapPointImageCycle fA η
  have hdec := curveCycle_mk_decomp fA z (markedMapPointImageCycle_nonneg fA n η)
  rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
  rw [hdec]
  refine AddSubmonoid.sum_mem _ fun x hx => ?_
  refine AddSubmonoid.nsmul_mem _ ?_ _
  apply AddSubmonoid.subset_closure
  refine ⟨⟨x.1, ?_⟩, ?_⟩
  · exact TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, x.2, rfl⟩
  · rfl

end HodgeAtoms
