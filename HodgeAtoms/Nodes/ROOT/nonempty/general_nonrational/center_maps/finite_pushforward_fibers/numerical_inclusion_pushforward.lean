module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- The proper numerical curve pushforward of a closed immersion restricts to the
effective monoids. The underlying map sends each integral curve to its closed image
with multiplicity one. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward"]
noncomputable def numericalInclusionPushforward
    {Z Y : SmoothProjectiveComplexVariety} (i : Z.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hbase : i ≫ Y.structureMap = Z.structureMap) :
    effectiveNumericalCurveClasses Z.structureMap →+ effectiveNumericalCurveClasses Y.structureMap := by
  classical
  let push := properNumericalCurvePushforward i hbase
  refine AddMonoidHom.codRestrict ((push.comp (effectiveNumericalCurveClasses Z.structureMap).subtype))
    (effectiveNumericalCurveClasses Y.structureMap) ?_
  rintro ⟨β, hβ⟩
  change push β ∈ effectiveNumericalCurveClasses Y.structureMap
  rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hβ
  induction hβ using AddSubmonoid.closure_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact AddSubmonoid.add_mem _ ha hb
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    have hp : Order.height p.val = 1 := by
      obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp p.property
      have hn' : n = 1 := Int.ofNat.inj hn
      simpa [hn'] using hheight
    let x : {x : Z.scheme // Order.height x = 1} := ⟨p.val, hp⟩
    have hsingle (V : SmoothProjectiveComplexVariety) (a : {x : V.scheme // Order.height x = 1}) :
        ((curveEquivalence V.scheme).symm (Finsupp.single a 1)).1 =
          Function.locallyFinsuppWithin.single a.1 1 := by
      rw [curveEquivalence, LinearEquiv.symm_symm]
      change (Finsupp.lsum ℤ _ (Finsupp.single a 1) : oneCycleGroup V.scheme).1 = _
      rw [Finsupp.lsum_single]
      rfl
    let z := (curveEquivalence Z.scheme).symm (Finsupp.single x 1)
    have hheight : Order.height (i x.1) = 1 := by
      apply properCycleMap_support i hbase z (i x.1)
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion]
      change z.1 x.1 ≠ 0
      simp [z, hsingle, Function.locallyFinsuppWithin.single_apply]
    let y : {y : Y.scheme // Order.height y = 1} := ⟨i x.1, hheight⟩
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
    apply AddSubmonoid.subset_closure
    refine ⟨⟨y.val, mem_pointsOfDimension.mpr ⟨1, y.property, rfl⟩⟩, ?_⟩
    apply congrArg (QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Y.structureMap L).ker))
    apply Subtype.ext
    change ((curveEquivalence Y.scheme).symm (Finsupp.single y 1)).1 =
      AlgebraicCycle.map i Order.height Order.height z.1
    change _ = AlgebraicCycle.map i Order.height Order.height
      ((curveEquivalence Z.scheme).symm (Finsupp.single x 1)).1
    rw [hsingle Y y, hsingle Z x]
    ext p
    by_cases hp : p ∈ Set.range i
    · obtain ⟨q, rfl⟩ := hp
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion]
      simp [y, Function.locallyFinsuppWithin.single_apply, i.isClosedEmbedding.injective.eq_iff]
    · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range i _ _ _ hp]
      have hne : p ≠ i x.1 := fun h => hp ⟨x.1, h.symm⟩
      simp [y, Function.locallyFinsuppWithin.single_apply, hne]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
