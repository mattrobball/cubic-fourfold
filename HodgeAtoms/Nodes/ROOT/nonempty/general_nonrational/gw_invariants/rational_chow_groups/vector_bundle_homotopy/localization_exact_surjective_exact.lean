module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.RingTheory.RegularLocalRing.Defs

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A class in the kernel of restriction comes from the closed substack pushforward.
`hdesc` is the descent hypothesis: the cycle-level proper pushforward along the closed
inclusion preserves rational equivalence, so it induces the quotient pushforward used
below (see `pushforward_descends`). -/
@[blueprint "localization_exact_surjective_exact"]
theorem chowLocalizationExactQuotient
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
    (k : ℤ)
    (hdesc : Submodule.map (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k) ≤
          rationalEquivalenceSubspace K X hX k) :
    let push : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k) →ₗ[ℚ]
      (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) :=
      (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mapQ
        (rationalEquivalenceSubspace K X hX k)
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (Submodule.map_le_iff_le_comap.mp hdesc)
    let restrict : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
      (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU k) :=
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k))
        (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k)
    ∀ x, restrict x = 0 → x ∈ Set.range push := by
  intro push restrict x hx
  -- zeta-unfold the two let-bound maps
  have hrestrict : ∀ y : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
      rationalEquivalenceSubspace K X hX k), restrict y =
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k))
        (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k) y := fun y => rfl
  have hpush : ∀ y : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k ⧸
      rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k), push y =
      (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mapQ
        (rationalEquivalenceSubspace K X hX k)
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (Submodule.map_le_iff_le_comap.mp hdesc) y := fun y => rfl
  have hpushval : ∀ a : rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k,
      (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mapQ
        (rationalEquivalenceSubspace K X hX k)
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (Submodule.map_le_iff_le_comap.mp hdesc)
        ((rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mkQ a) =
      (rationalEquivalenceSubspace K X hX k).mkQ
        ((cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a) :=
    fun a => LinearMap.congr_fun
      (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k)
        (rationalEquivalenceSubspace K X hX k)
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (h := Submodule.map_le_iff_le_comap.mp hdesc)) a
  -- family lemmas for the degree cast k + 0 = k, proved by cases on the degree equation
  have hcastApp : ∀ (d d' : ℤ) (h : d = d')
      (F : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d))
      (y : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k),
      cast (congrArg (fun e => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
            rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
          (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 e ⧸
            rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU e)) h) F y =
        cast (congrArg (fun e => rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1
            hU.2.2 e ⧸ rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU e) h) (F y) := by
    intro d d' h F y
    cases h
    rfl
  have hcastZeroInj : ∀ (d d' : ℤ) (h : d = d')
      (v : rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d),
      cast (congrArg (fun e => rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1
          hU.2.2 e ⧸ rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU e) h) v = 0 →
        v = 0 := by
    intro d d' h v hv
    cases h
    exact hv
  -- the value of `FlatPullback` on the class of a cycle
  have hval : ∀ a : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k,
      FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k
        ((rationalEquivalenceSubspace K X hX k).mkQ a) =
      (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0)).mkQ
        (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
          (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k a) :=
    fun a => by
      rw [FlatPullback_mkQ]
      exact LinearMap.congr_fun
        (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K X hX k)
          (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0))
          (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
            (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k)
          (h := flat_pullback_preserves_rat_equiv K hU hX (Z₀.openComplement X).2 hj 0 hjdim k)) a
  obtain ⟨α, hα⟩ := (rationalEquivalenceSubspace K X hX k).mkQ_surjective x
  rw [← hα] at hx
  rw [hrestrict, hcastApp (k + 0) k (Int.add_zero k), hval α] at hx
  -- the cycle-level flat pullback of α is rationally equivalent to zero on U
  have hx' : (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0)).mkQ
      (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k α) = 0 :=
    hcastZeroInj (k + 0) k (Int.add_zero k) _ hx
  have hmem : flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
      (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k α ∈
      rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0) := by
    have hk : flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k α ∈
        LinearMap.ker (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0)).mkQ :=
      LinearMap.mem_ker.mp hx'
    rwa [Submodule.ker_mkQ (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0))] at hk
  obtain ⟨ε, hεR, hερ⟩ := chowLocalizationRatEquivLift X Z₀ hX hU hj hjdim k _ hmem
  obtain ⟨γ, hγ⟩ := chowLocalizationRestrictKernel X Z₀ hX hZ hU hi hj hjdim k (α - ε)
    (by rw [map_sub, hερ, sub_self])
  have hε0 : (rationalEquivalenceSubspace K X hX k).mkQ ε = 0 := by
    have hk : ε ∈ LinearMap.ker (rationalEquivalenceSubspace K X hX k).mkQ := by
      rw [Submodule.ker_mkQ (rationalEquivalenceSubspace K X hX k)]
      exact hεR
    exact LinearMap.mem_ker.mp hk
  have hclass : (rationalEquivalenceSubspace K X hX k).mkQ
      ((cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) γ) =
      (rationalEquivalenceSubspace K X hX k).mkQ α := by
    rw [hγ, map_sub, hε0, sub_zero]
  rw [Set.mem_range]
  refine ⟨(rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mkQ γ, ?_⟩
  rw [hpush, hpushval γ, hclass, ← hα]

end HodgeAtoms.Stack
