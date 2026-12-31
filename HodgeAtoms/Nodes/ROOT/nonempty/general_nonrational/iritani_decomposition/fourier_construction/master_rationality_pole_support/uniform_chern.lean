module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_trivial
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.Topology.NoetherianSpace
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.chow_excision
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable (K : Type u) [Field K]

local notation "Test" => StackOver (Spec (CommRingCat.of K))
local notation "Graded" X => (Σ m : ℤ, rationalChowGroup (StackOver.X X) m)

/-- A family of lines on a stack with Noetherian point space gives a uniform
annihilator on all DM tests if, generically on each irreducible closed locus,
one of the lines becomes trivial on every integral closed subtest. -/
theorem exists_uniform_chern_word (Q : StackInGroupoids.{u}) {R : Type*}
    (L : R → StackFiniteLocallyFreeModule Q)
    (hL : ∀ r (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((L r).pullback x).rank t = 1) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
      dmFiniteTypeProperStacks.pointsTopology Q
    NoetherianSpace (dmFiniteTypeProperStacks.points Q) →
    (∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C →
      ∃ (Z : Set (dmFiniteTypeProperStacks.points Q)) (r : R), IsClosed Z ∧ Z ⊂ C ∧
        ∀ (X : Test) (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z → ∀ W : IntegralClosedSubstack X,
          Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
            (stackFiniteLocallyFree_pullback g (L r))).carrier ≅
            (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier)) →
    let cap := fun (X : Test) (hX : IsSeparatedDMFiniteType X)
        (g : StackInGroupoids.Hom X.X Q) (r : R) (x : Graded X) =>
      let M := stackFiniteLocallyFree_pullback g (L r)
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 M 1
          (stackFiniteLocallyFree_pullback_rank g (L r) 1 (hL r)))
      (⟨x.1 - 1, firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale M)
        x.1 x.2⟩ : Graded X)
    ∃ w : List R, ∀ (X : Test) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q) (x : Graded X), (w.foldr (cap X hX g) x).2 = 0 := by
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
    dmFiniteTypeProperStacks.pointsTopology Q
  intro hnoeth hgen cap
  refine exists_uniform_chow_annihilating_word K Q cap ?_ ?_ hnoeth ?_
  · intro X Y hX hY f hf hd g res r x
    let B := stackFiniteLocallyFree_pullback g (L r)
    let A := stackFiniteLocallyFree_pullback (f.left.vcomp g) (L r)
    have iB := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 B 1
        (stackFiniteLocallyFree_pullback_rank g (L r) 1 (hL r)))
    have iA := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 A 1
        (stackFiniteLocallyFree_pullback_rank (f.left.vcomp g) (L r) 1 (hL r)))
    have e := stackFiniteLocallyFree_toEtale_nonempty_iso
      (stackFiniteLocallyFree_pullbackCompIso f.left g (L r))
    have he := @firstChernChowOperation_flatPullback_reindex K _ X Y hX hY f hf 0 hd B A
      iB iA e x.1 (x.1 - 1) (by simp) (by simp) x.2
    have aux {a b c : ℤ} (u : rationalChowGroup X.X a) (v : rationalChowGroup X.X b)
        (ha : a = c) (hb : b = c) (h : rationalChowReindex ha u = rationalChowReindex hb v) :
        (⟨a, u⟩ : Graded X) = ⟨b, v⟩ := by
      subst a
      subst b
      rw [rationalChowReindex_rfl, rationalChowReindex_rfl] at h
      rw [h]
    exact aux (a := x.1 + (↑(0 : ℕ) : ℤ) - 1) (b := x.1 - 1 + (↑(0 : ℕ) : ℤ))
      (c := x.1 - 1) _ _ (by simp) (by simp) he
  · intro X Y hX hY f hf g push r x
    let B := stackFiniteLocallyFree_pullback g (L r)
    let A := stackFiniteLocallyFree_pullback (f.left.vcomp g) (L r)
    have hB := stackFiniteLocallyFree_pullback_rank g (L r) 1 (hL r)
    have iB := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 B 1 hB)
    have iA := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 A 1
        (stackFiniteLocallyFree_pullback_rank (f.left.vcomp g) (L r) 1 (hL r)))
    have iB' := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback f.left B) 1
        (stackFiniteLocallyFree_pullback_rank f.left B 1 hB))
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
      (stackFiniteLocallyFree_pullbackCompIso f.left g (L r))
    have he := @firstChernChowOperation_pushforward_toEtale K _ X Y hX hY f hf B iB iB' x.1 x.2
    have he' := @firstChernChowOperation_iso K _ X hX _ _ iB' iA e x.1
    rw [he'] at he
    exact congrArg (Sigma.mk (x.1 - 1) : rationalChowGroup Y.X (x.1 - 1) → Graded Y) he
  · intro C hC hirr
    obtain ⟨Z, r, hZ, hlt, ht⟩ := hgen C hC hirr
    refine ⟨Z, r, hZ, hlt, ?_⟩
    intro X hX g hg x
    let M := stackFiniteLocallyFree_pullback g (L r)
    have hm := stackFiniteLocallyFree_pullback_rank g (L r) 1 (hL r)
    have iM := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 M 1 hm)
    exact LinearMap.congr_fun
      (@firstChernChowOperation_zero_of_integral_trivial K _ X hX M hm iM (ht X g hg) x.1) x.2

end HodgeAtoms.Stack
