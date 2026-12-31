module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_rationally_trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
public import Mathlib.LinearAlgebra.Quotient.Defs

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every cycle on the total space of a rank-`l` vector bundle over a separated finite-type
Deligne–Mumford stack over a field in degree `j < l` is rationally equivalent to zero; the
rational Chow group of the total space in such degrees is a subsingleton. -/
theorem bundleTotalSpace_rationalChowGroup_subsingleton_of_degree_lt_rank {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (l : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 l E)
    (j : ℤ) (hj : j < l) :
    Subsingleton (rationalChowGroup
      (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of k))).X j) := by
  have hd : (j : ℤ) - l + l = j := by omega
  have core : Subsingleton (rationalChowGroup
      (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of k))).X
        ((j : ℤ) - l + l)) := by
    let V : StackOver (Spec (CommRingCat.of k)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    have hV : IsDeligneMumford V.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack V ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack V :=
      bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX l E bundle
    have allmem : ∀ z : rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 ((j : ℤ) - l + l),
        z ∈ rationalEquivalenceSubspace k V hV ((j : ℤ) - l + l) := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add f g hf hg => exact Submodule.add_mem _ hf hg
      | single W q =>
        have hmem := vectorBundleBelowRankCycleRationallyTrivial X hX l E bundle hV
          ((j : ℤ) - l) (by omega) ⟨W.1, W.2⟩
        rw [show Finsupp.single W q = q • Finsupp.single W (1 : ℚ) from by
          ext x
          by_cases hx : x = W
          · subst hx
            simp [smul_eq_mul]
          · simp [Finsupp.single_eq_of_ne, hx]]
        exact Submodule.smul_mem _ q hmem
    have hquot : Subsingleton (rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 ((j : ℤ) - l + l) ⧸
        rationalEquivalenceSubspace k V hV ((j : ℤ) - l + l)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨za, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨zb, rfl⟩ := Submodule.mkQ_surjective _ b
      have hzero : ∀ z, (rationalEquivalenceSubspace k V hV ((j : ℤ) - l + l)).mkQ z = 0 := by
        intro z
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero _]
        exact allmem z
      rw [hzero za, hzero zb]
    obtain ⟨eV, -⟩ := (rationalChowQuotientComparison V hV ((j : ℤ) - l + l)).exists
    exact (Equiv.subsingleton_congr eV.toEquiv).mp hquot
  rw [hd] at core
  exact core

end HodgeAtoms.Stack
