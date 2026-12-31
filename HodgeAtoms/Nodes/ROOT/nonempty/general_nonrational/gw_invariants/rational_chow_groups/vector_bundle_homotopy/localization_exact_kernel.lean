module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_open_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_no_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level kernel half of the localization sequence: a rational `k`-cycle on `X`
whose cycle-level flat pullback to the open complement `U` vanishes is the proper cycle
pushforward of a rational `k`-cycle on the closed substack `Z`. -/
@[blueprint "localization_exact_kernel"]
theorem chowLocalizationRestrictKernel
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (β : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k)
    (hβ : flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k β = 0) :
    β ∈ LinearMap.range (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) := by
  -- Only basis cycles contained in Z can occur in β: the open pullback of a basis
  -- cycle that meets U has a nonzero coefficient, and distinct such basis cycles
  -- have disjoint supports, so vanishing of the pullback kills every coefficient
  -- whose basis cycle is nonzero; every other coefficient has no inverse-image
  -- component and comes from the closed substack.
  have hSupZero : ∀ V : {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      V ∈ β.support →
      flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2
          (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2) = 0 := by
    intro V hV
    by_contra hne
    obtain ⟨Z, hZ⟩ := Finsupp.ne_iff.mp hne
    rw [Finsupp.zero_apply] at hZ
    have hZval : (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k β) Z = 0 := by
      rw [hβ]
      rfl
    have h1 : (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k β) Z
        = ∑ W ∈ β.support, (β W • flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2)) Z := by
      rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_apply, Finsupp.sum_apply]
      rfl
    have hZsum : ∑ W ∈ β.support, (β W • flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2)) Z = 0 := by
      rw [← h1]
      exact hZval
    have hsingle : ∑ W ∈ β.support, (β W • flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2)) Z
        = (β V • flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2)) Z :=
      Finset.sum_eq_single V (fun W _ hWV => by
        rw [Finsupp.smul_apply,
          chowLocalizationKernelOpenDisjoint X Z₀ hX hU hj hjdim k V W (fun h => hWV h.symm) Z hZ]
        simp) (fun hV' => by
        have hβV : β V = 0 := Finsupp.notMem_support_iff.mp hV'
        rw [Finsupp.smul_apply, hβV]
        simp)
    have h2 : (β V • flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2)) Z = 0 := by
      rw [← hZsum]
      exact hsingle.symm
    rw [Finsupp.smul_apply] at h2
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h (Finsupp.mem_support_iff.mp hV)
    · exact absurd h hZ
  have hNoComp : ∀ V : {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      V ∈ β.support → ∀ Z : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1,
      ¬ IsInverseImageComponent (Z₀.openComplement X).2 V.1 Z :=
    fun V hV => chowLocalizationKernelNoComponents X Z₀ hX hU hj hjdim k V (hSupZero V hV)
  obtain ⟨γ, hγ⟩ : ∃ γ : rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k,
      (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) γ = β := by
    classical
    refine ⟨β.sum (fun V c => if h : V ∈ β.support then
        c • Finsupp.single (Classical.choose
          (chowLocalizationKernelClosedPreimage X Z₀ hX hZ hU hi hj hjdim k V (hNoComp V h))) 1
      else 0), ?_⟩
    calc (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
          (β.sum (fun V c => if h : V ∈ β.support then
            c • Finsupp.single (Classical.choose
              (chowLocalizationKernelClosedPreimage X Z₀ hX hZ hU hi hj hjdim k V (hNoComp V h))) 1
          else 0))
        = ∑ V ∈ β.support, (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
            (if h : V ∈ β.support then (β V) • Finsupp.single (Classical.choose
              (chowLocalizationKernelClosedPreimage X Z₀ hX hZ hU hi hj hjdim k V (hNoComp V h))) 1
            else 0) := by
          show (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
              (∑ V ∈ β.support, (fun V c => if h : V ∈ β.support then
                c • Finsupp.single (Classical.choose
                  (chowLocalizationKernelClosedPreimage X Z₀ hX hZ hU hi hj hjdim k V (hNoComp V h))) 1
              else 0) V (β V))
            = ∑ V ∈ β.support, (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
              ((fun V c => if h : V ∈ β.support then
                c • Finsupp.single (Classical.choose
                  (chowLocalizationKernelClosedPreimage X Z₀ hX hZ hU hi hj hjdim k V (hNoComp V h))) 1
              else 0) V (β V))
          exact map_sum _ _ _
      _ = ∑ V ∈ β.support, ((β V) • Finsupp.single V 1) := by
          refine Finset.sum_congr rfl ?_
          intro V hV
          rw [dite_eq_left hV, map_smul]
          congr 1
          exact Classical.choose_spec
            (chowLocalizationKernelClosedPreimage X Z₀ hX hZ hU hi hj hjdim k V (hNoComp V hV))
      _ = β := by
          have h1 : (∑ V ∈ β.support, ((β V) • Finsupp.single V 1))
              = β.sum (fun V c => Finsupp.single V c) := by
            show (∑ V ∈ β.support, ((β V) • Finsupp.single V 1))
                = ∑ V ∈ β.support, (fun V c => Finsupp.single V c) V (β V)
            refine Finset.sum_congr rfl ?_
            intro V _
            exact Finsupp.smul_single_one V (β V)
          rw [h1]
          exact Finsupp.sum_single β
  exact ⟨γ, hγ⟩

end HodgeAtoms.Stack
