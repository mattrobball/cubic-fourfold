module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.first_marking_class
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.Sigma
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StarOrdered
import Mathlib.Topology.List
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.UniformSpace.Closeds

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

/-- The actual first-marking stabilization pulls the old virtual class back to the new
virtual class, shifting every rational Chow degree up by one. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.intrinsic_cone_pullback"]
theorem stableMapFirstMarkingVirtualClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∃ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1),
      IsProperStack g.left ∧
      ∀ k : ℤ,
        rationalChowFlatPullback hM' hM g flat 1 pure k (virtualFundamentalClass Y n β k) =
          virtualFundamentalClass Y (n + 1) β (k + 1) := by
  intro M M' g
  obtain ⟨hproper, hflat, hpure⟩ := actualStabilizationStableRange_morphism_properties Y n β hStable
  obtain ⟨_, _, hFT, hDM, hSep, _⟩ := stableMapDMRealization_properties.{0} Y n β
  obtain ⟨_, _, hFT', hDM', hSep', _⟩ := stableMapDMRealization_properties.{0} Y (n + 1) β
  let hM : IsSeparatedDMFiniteType M := ⟨hDM, hSep, hFT⟩
  let hM' : IsSeparatedDMFiniteType M' := ⟨hDM', hSep', hFT'⟩
  refine ⟨hM, hM', hflat, hpure, hproper, ?_⟩
  have hForg := stableMapForgettingObstructionMorphism Y n β hStable
  rw [stableMapUniversalSquareWith_eq] at hForg
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq, hData⟩ := hForg
  obtain ⟨hiM, hiB, hiC, hDM, hAlgB, hAlgC, hFaith, hRepP, hRepQ, hFamily, hCmp⟩ := hData
  obtain ⟨hUG, hUS, hDMU, hRepPU, hCat, hIUeA⟩ := hCmp
  obtain ⟨iU, eAbs, eπ, ep', hnbc1, hnbc2, hSlice, hAbsE, hCellP⟩ := hIUeA
  obtain ⟨hCell, hInner⟩ := hCellP
  rw [stableMapUniversalSquareWith_eq] at hInner
  obtain ⟨p₀', mp', hBG', hBS', hCG', hCS', iM', iB', iC', p', q', bCurve', ib', ip', iq',
      hData'⟩ := hInner
  obtain ⟨hiM', hiB', hiC', hDM', hAlgB', hAlgC', hFaith', hRepP', hRepQ', hFamily',
      hCmp', hInnerP⟩ := hData'
  obtain ⟨hUG', hUS', hDMU', hRepPU', hCat', hIUeA'⟩ := hCmp'
  obtain ⟨iU', eAbs', eπInner, epInner, hnbc1', hnbc2', hSlice', hAbsE', hCell'⟩ := hIUeA'
  obtain ⟨old, new, hC, d, i, e, e', square, E, _hCurve, _hNew, _hPart1, _hPart2,
      hApex, hFst, hSnd, hComm, hEtale, hOldCompat, hNewCompat⟩ := hInnerP
  have hC' : SmoothAlgebraicStackOfDimension
      (⟨(StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X,
        old.h⟩ : StackOver (Spec (.of ℂ))) (((n + 1 : ℕ) : ℤ) - 3) := by
    have hdim : ((n : ℤ) + 1 - 3) = (((n + 1 : ℕ) : ℤ) - 3) := by push_cast; omega
    exact ⟨hC.1, hC.2.1, fun x => hdim ▸ hC.2.2 x⟩
  have hπh := HodgeAtoms.hom_schemeStack_eq_of_iso (old.valid.2.1).some
  let πOver : StackOver.Hom
      (⟨(StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X,
        old.h⟩ : StackOver (Spec (.of ℂ)))
      (⟨(StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X,
        old.b⟩ : StackOver (Spec (.of ℂ))) :=
    StackOver.Hom.mk' q (fun T x => by
      have happ := congrArg (fun f => f.app (.mk (op T))) hπh
      have hpt := congrArg (fun F => F.toFunctor.obj x) happ
      exact congrArg (pt (yoneda.obj (Spec (.of ℂ)))) hpt)
  let hπFlat : IsRepresentableWith (HoldsViaSome @Flat) (Over.Hom.left πOver) := hRepQ
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let _ : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  exact firstMarkingClassOfObstructionSquare Y hd.choose n β
    g hflat hpure
    _ _ _ _ old new hC' πOver rfl hπFlat d i hEtale e e' square E
    hApex hFst hSnd hComm hOldCompat hNewCompat
    (fun z hz => by
      refine virtualFundamentalClass_eq_of_spec Y hd.choose n β z ?_
      rw [StableMapVirtualClassWithDegree_eq, isVirtualFundamentalClass_iff_of_dimension Y hd.choose]
      refine Eq.mpr (stableMapUniversalSquareWith_eq _ _ _ _ _ _) ?_
      exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
        hiM, hiB, hiC, hDM, hAlgB, hAlgC, hFaith, hRepP, hRepQ, hFamily,
        ⟨hUG, hUS, hDMU, hRepPU, hCat, iU, eAbs, eπ, ep', hnbc1, hnbc2, hSlice, hAbsE, hCell⟩, hz⟩)
    (fun z hz => by
      refine virtualFundamentalClass_eq_of_spec Y hd.choose (n + 1) β z ?_
      rw [StableMapVirtualClassWithDegree_eq, isVirtualFundamentalClass_iff_of_dimension Y hd.choose]
      refine Eq.mpr (stableMapUniversalSquareWith_eq _ _ _ _ _ _) ?_
      exact ⟨p₀', mp', hBG', hBS', hCG', hCS', iM', iB', iC', p', q', bCurve', ib', ip', iq',
        hiM', hiB', hiC', hDM', hAlgB', hAlgC', hFaith', hRepP', hRepQ', hFamily',
        ⟨hUG', hUS', hDMU', hRepPU', hCat', iU', eAbs', eπInner, epInner, hnbc1', hnbc2',
          hSlice', hAbsE', hCell'⟩, hz⟩)

end HodgeAtoms.Stack
