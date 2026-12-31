module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.excision_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.closed_cut
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.recurrence_algebra
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Lattice.Fold

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.filtered_excision

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open scoped BigOperators Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A filtration by contact order gives a uniform Chow annihilator with a single
factor for each supported positive contact order. -/
@[blueprint "HodgeAtoms.Stack.contact_simple_word"]
theorem contact_simple_word (K : Type u) [Field K]
    (Q : StackInGroupoids.{u})
    (N L χ : StackFiniteLocallyFreeModule Q)
    (hN : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = 1)
    (hL : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (hχ : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (χ.pullback x).rank t = 1)
    (F : ℕ → Set (dmFiniteTypeProperStacks.points Q))
    (P : ℕ → Prop) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
      dmFiniteTypeProperStacks.pointsTopology Q
    (∀ k, IsClosed (F k)) → Antitone F →
    NoetherianSpace (dmFiniteTypeProperStacks.points Q) →
    (∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q),
      Set.range (stackPointsMap g) ⊆ (F 1)ᶜ →
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g N) 1
          (stackFiniteLocallyFree_pullback_rank g N 1 hN))
      ∀ (m : ℤ) (x : rationalChowGroup X.X m),
        firstChernChowOperation X hX
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) m x = 0) →
    (∀ k : ℕ, 0 < k → (F k \ F (k + 1)).Nonempty → P k ∧
          ∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
            (g : StackInGroupoids.Hom X.X Q),
            Set.range (stackPointsMap g) ⊆ F k \ F (k + 1) →
            letI := etaleModuleHasRank_one_isInvertible _
              (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g N) 1
                (stackFiniteLocallyFree_pullback_rank g N 1 hN))
            letI := etaleModuleHasRank_one_isInvertible _
              (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
                (stackFiniteLocallyFree_pullback_rank g L 1 hL))
            ∀ (m : ℤ) (x : rationalChowGroup X.X m),
              firstChernChowOperation X hX
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) m x +
              (k : ℚ) • firstChernChowOperation X hX
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0) →
    (∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C → (∀ k, 0 < k → C ⊆ F k) →
      ∃ Z : Set (dmFiniteTypeProperStacks.points Q), IsClosed Z ∧ Z ⊂ C ∧
        ((∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g χ) 1
              (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) m x = 0) ∨
         (∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
              (stackFiniteLocallyFree_pullback_rank g L 1 hL))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0))) →
    ∃ (K_set : Finset ℕ) (_ : 0 ∉ K_set) (_ : ∀ k ∈ K_set, P k) (e_lam e_psi : ℕ),
      ∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
        (g : StackInGroupoids.Hom X.X Q)
        (eta_op psi_op lam_op : Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))),
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g N) 1
            (stackFiniteLocallyFree_pullback_rank g N 1 hN))
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
            (stackFiniteLocallyFree_pullback_rank g L 1 hL))
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g χ) 1
            (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
        (∀ d a, eta_op (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) d a) =
          DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (d - 1)
            (firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) d a)) →
        (∀ d a, psi_op (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) d a) =
          DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (d - 1)
            (firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) d a)) →
        (∀ d a, lam_op (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) d a) =
          DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (d - 1)
            (firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) d a)) →
        eta_op * lam_op ^ e_lam * psi_op ^ e_psi *
          ((K_set.sort (· ≤ ·)).map fun k : ℕ => (eta_op + (k : ℚ) • psi_op)).prod = 0 := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
    dmFiniteTypeProperStacks.pointsTopology Q
  intro hclosed hanti hnoeth h0 hfinite hgen
  let C₁ := F 1
  have hC₁ : IsClosed C₁ := hclosed 1
  let capLine := fun (M : StackFiniteLocallyFreeModule Q)
      (hM : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = 1)
      (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q)
      (m : ℤ) (x : rationalChowGroup X.X m) =>
    letI := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g M) 1
        (stackFiniteLocallyFree_pullback_rank g M 1 hM))
    firstChernChowOperation X hX
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M)) m x
  have flatLine : ∀ (M : StackFiniteLocallyFreeModule Q)
      (hM : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = 1)
      (X Y : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
      (hd : IsPureRelativeDimensionDMStacks f.left 0) (g : StackInGroupoids.Hom Y.X Q)
      (m : ℤ) (x : rationalChowGroup Y.X m),
      rationalChowReindex (by simp : m + (0 : ℕ) - 1 = m - 1)
          (capLine M hM X hX (f.left.vcomp g) (m + (0 : ℕ))
            (rationalChowFlatPullback hX hY f hf 0 hd m x)) =
        rationalChowReindex (by simp : m - 1 + (0 : ℕ) = m - 1)
          (rationalChowFlatPullback hX hY f hf 0 hd (m - 1) (capLine M hM Y hY g m x)) := by
    intro M hM X Y hX hY f hf hd g m x
    let B := stackFiniteLocallyFree_pullback g M
    let A := stackFiniteLocallyFree_pullback (f.left.vcomp g) M
    have iB := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 B 1
        (stackFiniteLocallyFree_pullback_rank g M 1 hM))
    have iA := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 A 1
        (stackFiniteLocallyFree_pullback_rank (f.left.vcomp g) M 1 hM))
    have e := stackFiniteLocallyFree_toEtale_nonempty_iso
      (stackFiniteLocallyFree_pullbackCompIso f.left g M)
    exact @firstChernChowOperation_flatPullback_reindex K _ X Y hX hY f hf 0 hd B A
      iB iA e m (m - 1) (by simp) (by simp) x
  have properLine : ∀ (M : StackFiniteLocallyFreeModule Q)
      (hM : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = 1)
      (X Y : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsProperMorphismDMStacks hX hY f)
      (g : StackInGroupoids.Hom Y.X Q) (m : ℤ) (x : rationalChowGroup X.X m),
      capLine M hM Y hY g m (chowProperPushforward K m hX hY f hf x) =
        chowProperPushforward K (m - 1) hX hY f hf (capLine M hM X hX (f.left.vcomp g) m x) := by
    intro M hM X Y hX hY f hf g m x
    let B := stackFiniteLocallyFree_pullback g M
    let A := stackFiniteLocallyFree_pullback (f.left.vcomp g) M
    have hB := stackFiniteLocallyFree_pullback_rank g M 1 hM
    have iB := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 B 1 hB)
    have iA := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 A 1
        (stackFiniteLocallyFree_pullback_rank (f.left.vcomp g) M 1 hM))
    have iB' := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback f.left B) 1
        (stackFiniteLocallyFree_pullback_rank f.left B 1 hB))
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
      (stackFiniteLocallyFree_pullbackCompIso f.left g M)
    have he := @firstChernChowOperation_pushforward_toEtale K _ X Y hX hY f hf B iB iB' m x
    have he' := @firstChernChowOperation_iso K _ X hX _ _ iB' iA e m
    rw [he'] at he
    exact he
  let Alpha := Unit ⊕ Unit ⊕ {k : ℕ // 0 < k ∧ P k}
  let op : ∀ (X : StackOver (Spec (CommRingCat.of K))), IsSeparatedDMFiniteType X →
      StackInGroupoids.Hom X.X Q → Alpha →
      (Σ m : ℤ, rationalChowGroup X.X m) → (Σ m : ℤ, rationalChowGroup X.X m) :=
    fun X hX g r x =>
      match r with
      | Sum.inl () => ⟨x.1 - 1, capLine χ hχ X hX g x.1 x.2⟩
      | Sum.inr (Sum.inl ()) => ⟨x.1 - 1, capLine L hL X hX g x.1 x.2⟩
      | Sum.inr (Sum.inr k) =>
          ⟨x.1 - 1, capLine N hN X hX g x.1 x.2 + (k.1 : ℚ) • capLine L hL X hX g x.1 x.2⟩
  have hflat : ∀ (X Y : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
      (hd : IsPureRelativeDimensionDMStacks f.left 0) (g : StackInGroupoids.Hom Y.X Q),
      let res : (Σ m : ℤ, rationalChowGroup Y.X m) → (Σ m : ℤ, rationalChowGroup X.X m) :=
        fun x => ⟨_, rationalChowFlatPullback hX hY f hf 0 hd x.1 x.2⟩
      ∀ r x, op X hX (f.left.vcomp g) r (res x) = res (op Y hY g r x) := by
    intro X Y hX hY f hf hd g res r x
    have aux {a b c : ℤ} (u : rationalChowGroup X.X a) (v : rationalChowGroup X.X b)
        (ha : a = c) (hb : b = c) (h : rationalChowReindex ha u = rationalChowReindex hb v) :
        (⟨a, u⟩ : Σ m : ℤ, rationalChowGroup X.X m) = ⟨b, v⟩ := by
      subst a; subst b
      rw [rationalChowReindex_rfl, rationalChowReindex_rfl] at h
      rw [h]
    rcases r with ⟨⟩ | (⟨⟩ | k)
    · dsimp only [res, op]
      exact aux _ _ (by simp) (by simp) (flatLine χ hχ X Y hX hY f hf hd g x.1 x.2)
    · dsimp only [res, op]
      exact aux _ _ (by simp) (by simp) (flatLine L hL X Y hX hY f hf hd g x.1 x.2)
    · dsimp only [res, op]
      refine aux (c := x.1 - 1) _ _ (by simp) (by simp) ?_
      rw [map_add, map_smul, map_add, map_smul, map_add, map_smul,
        flatLine N hN X Y hX hY f hf hd g x.1 x.2,
        flatLine L hL X Y hX hY f hf hd g x.1 x.2]
  have hproper : ∀ (X Y : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (hY : IsSeparatedDMFiniteType Y)
      (f : StackOver.Hom X Y) (hf : IsProperMorphismDMStacks hX hY f)
      (g : StackInGroupoids.Hom Y.X Q),
      let push : (Σ m : ℤ, rationalChowGroup X.X m) → (Σ m : ℤ, rationalChowGroup Y.X m) :=
        fun x => ⟨x.1, chowProperPushforward K x.1 hX hY f hf x.2⟩
      ∀ r x, op Y hY g r (push x) = push (op X hX (f.left.vcomp g) r x) := by
    intro X Y hX hY f hf g push r x
    rcases r with ⟨⟩ | (⟨⟩ | k)
    · exact congrArg (Sigma.mk (x.1 - 1) : rationalChowGroup Y.X (x.1 - 1) →
          Σ m : ℤ, rationalChowGroup Y.X m)
        (properLine χ hχ X Y hX hY f hf g x.1 x.2)
    · exact congrArg (Sigma.mk (x.1 - 1) : rationalChowGroup Y.X (x.1 - 1) →
          Σ m : ℤ, rationalChowGroup Y.X m)
        (properLine L hL X Y hX hY f hf g x.1 x.2)
    · refine congrArg (Sigma.mk (x.1 - 1) : rationalChowGroup Y.X (x.1 - 1) →
          Σ m : ℤ, rationalChowGroup Y.X m) ?_
      dsimp only [push, op]
      rw [map_add, map_smul, properLine N hN X Y hX hY f hf g x.1 x.2,
        properLine L hL X Y hX hY f hf g x.1 x.2]
  let I₁ := Σ X : StackOver (Spec (CommRingCat.of K)),
    PSigma fun _ : IsSeparatedDMFiniteType X =>
    PSigma fun g : StackInGroupoids.Hom X.X Q => Set.range (stackPointsMap g) ⊆ C₁
  let image₁ : I₁ → Set (dmFiniteTypeProperStacks.points Q) :=
    fun i => Set.range (stackPointsMap i.2.2.1)
  let M₁ : I₁ → Type _ := fun i => Σ m : ℤ, rationalChowGroup i.1.X m
  let vanishes₁ : ∀ i, M₁ i → Prop := fun _ x => x.2 = 0
  let act₁ : ∀ i, Alpha → M₁ i → M₁ i := fun i => op i.1 i.2.1 i.2.2.1
  let fPos : Alpha → Option ℕ := fun
    | Sum.inr (Sum.inr j) => some j.1
    | _ => none
  have hw₁ : ∃ w₁ : List Alpha, (w₁.filterMap fPos).Nodup ∧
      ∀ i x, vanishes₁ i (w₁.foldr (act₁ i) x) := by
    refine HodgeAtoms.simple_word_of_filtered_excision image₁ M₁ vanishes₁ act₁
      ?_ ?_ F hclosed hanti (fun i => i.2.2.2) fPos ⟨Sum.inl (), rfl⟩ ?_ ?_
    · rintro ⟨X, hX, g, _⟩ he ⟨m, x⟩
      let _ : IsEmpty (StackPoints X.X) := ⟨fun a => he ⟨a, rfl⟩⟩
      exact (rationalChowGroup_subsingleton_of_isEmpty X.X m).elim x 0
    · rintro ⟨X, hX, g, hgC₁⟩ C hC
      have hg : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
          (dmFiniteTypeProperStacks.pointsTopology Q) (stackPointsMap g) := by
        obtain ⟨p, hp, h⟩ := stackPoints_map_continuous g
        have heq : p = stackPointsMap g := by
          funext x
          induction x using Quot.ind with
          | _ a =>
            exact (h a).trans (stackPointsMap_mk g a.S a.isSpecOfField a.x).symm
        rw [← heq]
        exact hp
      obtain ⟨Z, hz, hu⟩ := exists_closedSubstack_cutting_point_map X hX _ hg C hC
      obtain ⟨hZ, hU, hi, hj, hd, _⟩ := chowLocalizationSequence X Z hX
      let i := Z.inclusionOver X
      let j := (Z.openComplement X).2
      have hu_range : Set.range (stackPointsMap (j.left.vcomp g)) ⊆
          Set.range (stackPointsMap g) \ C := by
        rintro _ ⟨a, rfl⟩
        have he := stackPointsMap_vcomp_apply j.left g a
        exact ⟨⟨_, he.symm⟩, fun h => hu a (he ▸ h)⟩
      have hz_range : Set.range (stackPointsMap (i.left.vcomp g)) ⊆ C := by
        rintro _ ⟨a, rfl⟩
        exact (stackPointsMap_vcomp_apply i.left g a).symm ▸ hz a
      have hz_sub : Set.range (stackPointsMap (i.left.vcomp g)) ⊆ C₁ := by
        rintro _ ⟨a, rfl⟩
        have he := stackPointsMap_vcomp_apply i.left g a
        exact hgC₁ ⟨_, he.symm⟩
      have hu_sub : Set.range (stackPointsMap (j.left.vcomp g)) ⊆ C₁ :=
        fun _ hx => hgC₁ (hu_range hx).1
      let res : (Σ m : ℤ, rationalChowGroup X.X m) →
          (Σ m : ℤ, rationalChowGroup (Z.openComplement X).1.X m) := fun x =>
        ⟨_, rationalChowFlatPullback hU hX j hj 0 hd x.1 x.2⟩
      let push : (Σ m : ℤ, rationalChowGroup (Z.toStackOver X).X m) →
          (Σ m : ℤ, rationalChowGroup X.X m) := fun x =>
        ⟨x.1, chowProperPushforward K x.1 hZ hX i hi x.2⟩
      refine ⟨⟨_, hU, j.left.vcomp g, hu_sub⟩, ⟨_, hZ, i.left.vcomp g, hz_sub⟩, res, push,
        hu_range, hz_range, hflat _ _ hU hX j hj hd g, hproper _ _ hZ hX i hi g, ?_, ?_⟩
      · rintro ⟨m, x⟩ hx
        obtain ⟨y, hy⟩ := exists_chowProperPushforward_of_openComplement_eq_zero
          X Z hX hZ hU hi hj hd m x hx
        exact ⟨⟨m, y⟩, congrArg (Sigma.mk m : rationalChowGroup X.X m →
          Σ d : ℤ, rationalChowGroup X.X d) hy.symm⟩
      · rintro ⟨m, y⟩ hy
        change y = 0 at hy
        change chowProperPushforward K m hZ hX i hi y = 0
        rw [hy, map_zero]
    · intro k hk hn
      obtain ⟨hp, hv⟩ := hfinite k hk hn
      exact ⟨Sum.inr (Sum.inr ⟨k, hk, hp⟩), rfl, fun i hi x =>
        hv i.1 i.2.1 i.2.2.1 hi x.1 x.2⟩
    · intro C hC hirr hsub
      obtain ⟨Z, hZ, hlt, hlam | hpsi⟩ := hgen C hC hirr hsub
      · exact ⟨Z, Sum.inl (), rfl, hZ, hlt, fun i hi x => hlam i.1 i.2.1 i.2.2.1 hi x.1 x.2⟩
      · exact ⟨Z, Sum.inr (Sum.inl ()), rfl, hZ, hlt, fun i hi x =>
          hpsi i.1 i.2.1 i.2.2.1 hi x.1 x.2⟩
  obtain ⟨w₁, hnodup, hw₁⟩ := hw₁
  have hall : ∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q) (m : ℤ) (x : rationalChowGroup X.X m),
      (w₁.foldr (op X hX g) ⟨m - 1, capLine N hN X hX g m x⟩).2 = 0 := by
    intro X hX g m x
    have hg : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
        (dmFiniteTypeProperStacks.pointsTopology Q) (stackPointsMap g) := by
      obtain ⟨p, hp, h⟩ := stackPoints_map_continuous g
      have heq : p = stackPointsMap g := by
        funext a
        induction a using Quot.ind with
        | _ a =>
          exact (h a).trans (stackPointsMap_mk g a.S a.isSpecOfField a.x).symm
      rw [← heq]
      exact hp
    obtain ⟨Z, hz, hu⟩ := exists_closedSubstack_cutting_point_map X hX _ hg C₁ hC₁
    obtain ⟨hZ, hU, hi, hj, hd, _⟩ := chowLocalizationSequence X Z hX
    let i := Z.inclusionOver X
    let j := (Z.openComplement X).2
    have hu_comp : Set.range (stackPointsMap (j.left.vcomp g)) ⊆ C₁ᶜ := by
      rintro _ ⟨a, rfl⟩
      have he := stackPointsMap_vcomp_apply j.left g a
      exact fun h => hu a (he ▸ h)
    have hz_sub : Set.range (stackPointsMap (i.left.vcomp g)) ⊆ C₁ := by
      rintro _ ⟨a, rfl⟩
      exact (stackPointsMap_vcomp_apply i.left g a).symm ▸ hz a
    have hres0 : rationalChowFlatPullback hU hX j hj 0 hd (m - 1) (capLine N hN X hX g m x) = 0 := by
      have hf := flatLine N hN _ X hU hX j hj hd g m x
      have hz0 : capLine N hN _ hU (j.left.vcomp g) (m + (0 : ℕ))
          (rationalChowFlatPullback hU hX j hj 0 hd m x) = 0 :=
        h0 _ hU (j.left.vcomp g) hu_comp _ _
      rw [hz0, map_zero] at hf
      have hf' := congrArg (rationalChowReindex (by simp : m - 1 = m - 1 + (0 : ℕ))) hf.symm
      rw [rationalChowReindex_trans, rationalChowReindex_rfl, map_zero] at hf'
      exact hf'
    obtain ⟨y, hy⟩ := exists_chowProperPushforward_of_openComplement_eq_zero
      X Z hX hZ hU hi hj hd (m - 1) (capLine N hN X hX g m x) hres0
    let push : (Σ d : ℤ, rationalChowGroup (Z.toStackOver X).X d) →
        (Σ d : ℤ, rationalChowGroup X.X d) := fun z =>
      ⟨z.1, chowProperPushforward K z.1 hZ hX i hi z.2⟩
    have hy' : (⟨m - 1, capLine N hN X hX g m x⟩ : Σ d : ℤ, rationalChowGroup X.X d) =
        push ⟨m - 1, y⟩ :=
      congrArg (Sigma.mk (m - 1) : rationalChowGroup X.X (m - 1) →
        Σ d : ℤ, rationalChowGroup X.X d) hy.symm
    rw [hy', List.foldr_hom push (hproper _ X hZ hX i hi g)]
    have hkill := hw₁ ⟨Z.toStackOver X, hZ, i.left.vcomp g, hz_sub⟩ ⟨m - 1, y⟩
    change chowProperPushforward K _ hZ hX i hi _ = 0
    rw [hkill, map_zero]
  let posList : List ℕ := w₁.filterMap fPos
  let K_set : Finset ℕ := posList.toFinset
  have hK_prop : ∀ k ∈ K_set, 0 < k ∧ P k := by
    intro k hk
    have hmem : k ∈ posList := List.mem_toFinset.mp hk
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hmem
    rcases a with ⟨⟩ | (⟨⟩ | j)
    · simp [fPos] at ha
    · simp [fPos] at ha
    · simp only [fPos, Option.some.injEq] at ha
      subst ha
      exact j.2
  have h0_not_mem : 0 ∉ K_set := fun h0 => Nat.lt_irrefl 0 (hK_prop 0 h0).1
  let e_lam : ℕ := w₁.count (Sum.inl ())
  let e_psi : ℕ := w₁.count (Sum.inr (Sum.inl ()))
  let N_exp : ℕ → ℕ := fun k => posList.count k
  refine ⟨K_set, h0_not_mem, fun k hk => (hK_prop k hk).2, e_lam, e_psi, ?_⟩
  intro X hX g eta_op psi_op lam_op heta hpsi hlam
  have comm_of_lof : ∀ (M₁ M₂ : StackFiniteLocallyFreeModule Q)
      (hM₁ : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₁.pullback x).rank t = 1)
      (hM₂ : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₂.pullback x).rank t = 1)
      (f₁ f₂ : Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))),
      (∀ d a, f₁ (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (d - 1) (capLine M₁ hM₁ X hX g d a)) →
      (∀ d a, f₂ (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (d - 1) (capLine M₂ hM₂ X hX g d a)) →
      Commute f₁ f₂ := by
    intro M₁ M₂ hM₁ hM₂ f₁ f₂ hf₁ hf₂
    apply LinearMap.ext
    intro y
    refine directSum_eq_of_lof (f₁ * f₂) (f₂ * f₁) (fun d a => ?_) y
    simp only [mul_apply_eq_comp, hf₁, hf₂]
    let _ := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g M₁) 1
        (stackFiniteLocallyFree_pullback_rank g M₁ 1 hM₁))
    let _ := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g M₂) 1
        (stackFiniteLocallyFree_pullback_rank g M₂ 1 hM₂))
    exact congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (d - 1 - 1))
      (firstChernChowOperation_commutativity X hX _ _ d a)
  have hcomm_ep : Commute eta_op psi_op := comm_of_lof N L hN hL eta_op psi_op heta hpsi
  have hcomm_el : Commute eta_op lam_op := comm_of_lof N χ hN hχ eta_op lam_op heta hlam
  have hcomm_pl : Commute psi_op lam_op := comm_of_lof L χ hL hχ psi_op lam_op hpsi hlam
  let S : Subring (Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))) :=
    Subring.closure {eta_op, psi_op, lam_op}
  have hScomm : ∀ u v : S, u * v = v * u := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    apply Subtype.ext
    change u * v = v * u
    have hgen : ∀ x ∈ ({eta_op, psi_op, lam_op} : Set _),
        ∀ y ∈ ({eta_op, psi_op, lam_op} : Set _), Commute x y := by
      intro x hx y hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact Commute.refl _
      · exact hcomm_ep
      · exact hcomm_el
      · exact hcomm_ep.symm
      · exact Commute.refl _
      · exact hcomm_pl
      · exact hcomm_el.symm
      · exact hcomm_pl.symm
      · exact Commute.refl _
    have hleft : ∀ y ∈ ({eta_op, psi_op, lam_op} : Set _), Commute u y := by
      intro y hy
      induction hu using Subring.closure_induction with
      | mem x hx => exact hgen x hx y hy
      | zero => exact Commute.zero_left y
      | one => exact Commute.one_left y
      | add _ _ _ _ ha hb => exact ha.add_left hb
      | neg x _ ha =>
        exact LinearMap.ext fun z => by
          have hxz := LinearMap.congr_fun ha.eq z
          simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg] at hxz ⊢
          rw [hxz]
      | mul _ _ _ _ ha hb => exact ha.mul_left hb
    refine (?_ : Commute u v).eq
    induction hv using Subring.closure_induction with
    | mem y hy => exact hleft y hy
    | zero => exact Commute.zero_right u
    | one => exact Commute.one_right u
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | neg x _ ha =>
      exact LinearMap.ext fun z => by
        have hxz := LinearMap.congr_fun ha.eq z
        simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg] at hxz ⊢
        rw [hxz]
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hScomm }
  let eS : S := ⟨eta_op, Subring.subset_closure (by simp)⟩
  let pS : S := ⟨psi_op, Subring.subset_closure (by simp)⟩
  let lS : S := ⟨lam_op, Subring.subset_closure (by simp)⟩
  let evalAS : Alpha → S := fun
    | Sum.inl () => lS
    | Sum.inr (Sum.inl ()) => pS
    | Sum.inr (Sum.inr k) => eS + (k.1 : S) * pS
  have heval_coe : ∀ r : Alpha, ((evalAS r : S) : Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))) =
      match r with
      | Sum.inl () => lam_op
      | Sum.inr (Sum.inl ()) => psi_op
      | Sum.inr (Sum.inr k) => eta_op + (k.1 : ℚ) • psi_op := by
    intro r
    rcases r with ⟨⟩ | (⟨⟩ | k)
    · rfl
    · rfl
    · change eta_op + ((k.1 : ℕ) : Module.End ℚ _) * psi_op = eta_op + (k.1 : ℚ) • psi_op
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  have hfold : ∀ (w : List Alpha) (d : ℤ) (a : rationalChowGroup X.X d),
      (((w.map evalAS).prod : S) : Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X)))
          (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (w.foldr (op X hX g) ⟨d, a⟩).1
          (w.foldr (op X hX g) ⟨d, a⟩).2 := by
    intro w
    induction w with
    | nil =>
      intro d a
      rfl
    | cons r t ih =>
      intro d a
      rw [List.map_cons, List.prod_cons, Subring.coe_mul, mul_apply_eq_comp, ih,
        List.foldr_cons, heval_coe r]
      rcases r with ⟨⟩ | (⟨⟩ | k)
      · exact hlam _ _
      · exact hpsi _ _
      · change (eta_op + (k.1 : ℚ) • psi_op) _ = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, heta, hpsi, ← map_smul, ← map_add]
  have hcollectS : ∀ w : List Alpha,
      (w.map evalAS).prod =
        lS ^ (w.count (Sum.inl ())) * pS ^ (w.count (Sum.inr (Sum.inl ()))) *
          ∏ k ∈ (w.filterMap fPos).toFinset,
            (eS + (k : S) * pS) ^ (w.filterMap fPos).count k := by
    intro w
    induction w with
    | nil => simp [fPos]
    | cons r t ih =>
      rw [List.map_cons, List.prod_cons, ih]
      rcases r with ⟨⟩ | (⟨⟩ | ⟨k, hkpos, hkP⟩)
      · have hc1 : (Sum.inl () :: t : List Alpha).count (Sum.inl ()) = t.count (Sum.inl ()) + 1 := by simp
        have hc2 : (Sum.inl () :: t : List Alpha).count (Sum.inr (Sum.inl ())) =
            t.count (Sum.inr (Sum.inl ())) := by simp
        have hfm : (Sum.inl () :: t : List Alpha).filterMap fPos = t.filterMap fPos := rfl
        rw [hc1, hc2, hfm, pow_succ']
        change lS * _ = _
        ring
      · have hc1 : (Sum.inr (Sum.inl ()) :: t : List Alpha).count (Sum.inl ()) =
            t.count (Sum.inl ()) := by simp
        have hc2 : (Sum.inr (Sum.inl ()) :: t : List Alpha).count (Sum.inr (Sum.inl ())) =
            t.count (Sum.inr (Sum.inl ())) + 1 := by simp
        have hfm : (Sum.inr (Sum.inl ()) :: t : List Alpha).filterMap fPos = t.filterMap fPos := rfl
        rw [hc1, hc2, hfm, pow_succ']
        change pS * _ = _
        ring
      · have hc1 : (Sum.inr (Sum.inr ⟨k, hkpos, hkP⟩) :: t : List Alpha).count (Sum.inl ()) =
            t.count (Sum.inl ()) := by simp
        have hc2 : (Sum.inr (Sum.inr ⟨k, hkpos, hkP⟩) :: t : List Alpha).count (Sum.inr (Sum.inl ())) =
            t.count (Sum.inr (Sum.inl ())) := by simp
        have hfm : (Sum.inr (Sum.inr ⟨k, hkpos, hkP⟩) :: t : List Alpha).filterMap fPos =
            k :: t.filterMap fPos := rfl
        rw [hc1, hc2, hfm]
        set l := t.filterMap fPos
        have htoF : (k :: l).toFinset = insert k l.toFinset := List.toFinset_cons
        rw [htoF]
        change (eS + (k : S) * pS) * _ = _
        rw [mul_left_comm]
        congr 1
        by_cases hk : k ∈ l.toFinset
        · rw [Finset.insert_eq_of_mem hk, ← Finset.mul_prod_erase _ _ hk,
            ← Finset.mul_prod_erase _ _ hk]
          have hcnt : (k :: l).count k = l.count k + 1 := by simp
          rw [hcnt, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]
        · rw [Finset.prod_insert hk]
          have hk0 : l.count k = 0 := List.count_eq_zero.mpr (fun h => hk (List.mem_toFinset.mpr h))
          have hcnt : (k :: l).count k = 1 := by simp [hk0]
          rw [hcnt, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]
  have hprod_eta : (((w₁.map evalAS).prod : S) : Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))) *
      eta_op = 0 := by
    apply LinearMap.ext
    intro y
    refine directSum_eq_of_lof _ 0 (fun d a => ?_) y
    rw [mul_apply_eq_comp, heta, hfold, hall X hX g d a, map_zero, LinearMap.zero_apply]
  have hsort : ((K_set.sort (· ≤ ·)).map fun k : ℕ => eta_op + (k : ℚ) • psi_op).prod =
      ((∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k : S) :
        Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))) := by
    have h1 : (∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k) =
        ((K_set.sort (· ≤ ·)).map fun k : ℕ => eS + (k : S) * pS).prod := by
      have hnd : (K_set.sort (· ≤ ·)).Nodup := K_set.sort_nodup _
      rw [← List.prod_toFinset _ hnd]
      refine Finset.prod_congr ?_ ?_
      · ext k
        simp
      · intro k hk
        rw [show N_exp k = 1 from List.count_eq_one_of_mem hnodup
          (List.mem_toFinset.mp (show k ∈ K_set by simpa using hk)), pow_one]
    rw [h1, SubmonoidClass.coe_list_prod, List.map_map]
    congr 1
  have hSzero : ((eS * lS ^ e_lam * pS ^ e_psi *
      ∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k : S) :
      Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))) = 0 := by
    have hcommS : eS * lS ^ e_lam * pS ^ e_psi * ∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k =
        (w₁.map evalAS).prod * eS := by
      rw [hcollectS w₁]
      ring
    rw [hcommS, Subring.coe_mul]
    exact hprod_eta
  rw [hsort]
  simpa only [Subring.coe_mul, SubmonoidClass.coe_pow] using hSzero

end HodgeAtoms.Stack
