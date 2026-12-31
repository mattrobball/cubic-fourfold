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

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open scoped BigOperators Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- First Chern operation additivity for the Cartesian tensor product of two rank-one
`StackFiniteLocallyFreeModule`s on a separated finite-type DM stack over a field. -/
theorem firstChernChowOperation_stackTensor {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (M N : StackFiniteLocallyFreeModule Y.X)
    [iM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale M)]
    [iN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale N)]
    [iMN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor M N))]
    (m : ℤ) :
    firstChernChowOperation Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor M N)) m =
      firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale M) m +
      firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale N) m := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1 M N
  let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
  have : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toComm.obj (stackFiniteLocallyFree_toEtale M)) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iM)
  have : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toComm.obj (stackFiniteLocallyFree_toEtale N)) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iN)
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (fromComm.obj (TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing Y.X.toSchPseudofunctor)
        (toComm.obj (stackFiniteLocallyFree_toEtale M))
        (toComm.obj (stackFiniteLocallyFree_toEtale N)))) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
        (R := structureSheafCommRing Y.X.toSchPseudofunctor)
        (M := toComm.obj (stackFiniteLocallyFree_toEtale M))
        (N := toComm.obj (stackFiniteLocallyFree_toEtale N)))
  exact (firstChernChowOperation_iso Y hY _ _ e m).trans
    (firstChernChowOperation_tensor_additivity Y hY
      (stackFiniteLocallyFree_toEtale M) (stackFiniteLocallyFree_toEtale N) m)

/-- Uniform excision on a stack with Noetherian point space for three rank-one lines `N` (`η`),
`L` (`ψ`) and `χ` (`λ`), with `η` vanishing outside a closed locus `C₁` and `λ`, `ψ`, or
`η + k ψ` (`k > 0`, `P k`) vanishing generically on each irreducible closed subset of `C₁`.
The resulting annihilator has exactly one factor of `η` and only supported positive contact
orders `k` satisfying `P k`. -/
theorem exists_uniform_contact_chern_word (K : Type u) [Field K]
    (Q : StackInGroupoids.{u})
    (N L χ : StackFiniteLocallyFreeModule Q)
    (hN : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = 1)
    (hL : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (hχ : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base), (χ.pullback x).rank t = 1)
    (C₁ : Set (dmFiniteTypeProperStacks.points Q))
    (P : ℕ → Prop) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
      dmFiniteTypeProperStacks.pointsTopology Q
    IsClosed C₁ →
    NoetherianSpace (dmFiniteTypeProperStacks.points Q) →
    (∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q),
      Set.range (stackPointsMap g) ⊆ C₁ᶜ →
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g N) 1
          (stackFiniteLocallyFree_pullback_rank g N 1 hN))
      ∀ (m : ℤ) (x : rationalChowGroup X.X m),
        firstChernChowOperation X hX
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g N)) m x = 0) →
    (∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C → C ⊆ C₁ →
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
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0) ∨
         (∃ k : ℕ, 0 < k ∧ P k ∧
          ∀ (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
            (g : StackInGroupoids.Hom X.X Q),
            Set.range (stackPointsMap g) ⊆ C \ Z →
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
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0))) →
    ∃ (K_set : Finset ℕ) (_ : 0 ∉ K_set) (_ : ∀ k ∈ K_set, P k) (e_lam e_psi : ℕ)
        (N_exp : ℕ → ℕ),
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
          ((K_set.sort (· ≤ ·)).map fun k : ℕ => (eta_op + (k : ℚ) • psi_op) ^ N_exp k).prod = 0 := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
    dmFiniteTypeProperStacks.pointsTopology Q
  intro hC₁ hnoeth h0 hgen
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
  have hw₁ : ∃ w₁ : List Alpha, ∀ i x, vanishes₁ i (w₁.foldr (act₁ i) x) := by
    apply HodgeAtoms.exists_annihilating_word_of_noetherian_excision image₁ M₁ vanishes₁ act₁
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
    · intro C hC hirr
      by_cases hsub : C ⊆ C₁
      · obtain ⟨Z, hZ, hlt, hcase⟩ := hgen C hC hirr hsub
        rcases hcase with hlam | hpsi | ⟨k, hkpos, hkP, hcon⟩
        · exact ⟨Z, Sum.inl (), hZ, hlt, fun i hi x => hlam i.1 i.2.1 i.2.2.1 hi x.1 x.2⟩
        · exact ⟨Z, Sum.inr (Sum.inl ()), hZ, hlt, fun i hi x => hpsi i.1 i.2.1 i.2.2.1 hi x.1 x.2⟩
        · exact ⟨Z, Sum.inr (Sum.inr ⟨k, hkpos, hkP⟩), hZ, hlt,
            fun i hi x => hcon i.1 i.2.1 i.2.2.1 hi x.1 x.2⟩
      · refine ⟨C ∩ C₁, Sum.inl (), hC.inter hC₁, ?_, ?_⟩
        · exact ⟨Set.inter_subset_left, fun h => hsub (fun x hx => (h hx).2)⟩
        · rintro ⟨X, hX, g, hgC₁⟩ hi ⟨m, x⟩
          have hempty : IsEmpty (StackPoints X.X) := ⟨fun a =>
            have h1 := hi ⟨a, rfl⟩
            have h2 := hgC₁ ⟨a, rfl⟩
            h1.2 ⟨h1.1, h2⟩⟩
          exact (rationalChowGroup_subsingleton_of_isEmpty X.X (m - 1)).elim _ 0
  obtain ⟨w₁, hw₁⟩ := hw₁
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
  let fPos : Alpha → Option ℕ := fun
    | Sum.inr (Sum.inr j) => some j.1
    | _ => none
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
  refine ⟨K_set, h0_not_mem, fun k hk => (hK_prop k hk).2, e_lam, e_psi, N_exp, ?_⟩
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
  have hsort : ((K_set.sort (· ≤ ·)).map fun k : ℕ => (eta_op + (k : ℚ) • psi_op) ^ N_exp k).prod =
      ((∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k : S) :
        Module.End ℚ (DirectSum ℤ (rationalChowGroup X.X))) := by
    have h1 : (∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k) =
        ((K_set.sort (· ≤ ·)).map fun k : ℕ => (eS + (k : S) * pS) ^ N_exp k).prod := by
      have hnd : (K_set.sort (· ≤ ·)).Nodup := K_set.sort_nodup _
      rw [← List.prod_toFinset _ hnd]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext k
      simp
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

/-- Combine finitely many contact-annihilating words (each having a single factor of `η` and
supported positive contact orders `k` with `P k`) into a single common word with still only
one factor of `η`. -/
theorem exists_uniform_contact_chern_word_finset {ι : Type*} (F : Finset ι)
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)]
    (eta psi lam : ∀ i, R i)
    (hcomm_ep : ∀ i ∈ F, Commute (eta i) (psi i))
    (hcomm_el : ∀ i ∈ F, Commute (eta i) (lam i))
    (hcomm_pl : ∀ i ∈ F, Commute (psi i) (lam i))
    (P : ℕ → Prop)
    (hword : ∀ i ∈ F, ∃ (K_i : Finset ℕ) (_ : 0 ∉ K_i) (_ : ∀ k ∈ K_i, P k)
      (e_lam_i e_psi_i : ℕ) (N_i : ℕ → ℕ),
      eta i * lam i ^ e_lam_i * psi i ^ e_psi_i *
        ((K_i.sort (· ≤ ·)).map fun k : ℕ => (eta i + (k : ℚ) • psi i) ^ N_i k).prod = 0) :
    ∃ (K_set : Finset ℕ) (_ : 0 ∉ K_set) (_ : ∀ k ∈ K_set, P k) (e_lam e_psi : ℕ)
      (N_exp : ℕ → ℕ),
      ∀ i ∈ F, eta i * lam i ^ e_lam * psi i ^ e_psi *
        ((K_set.sort (· ≤ ·)).map fun k : ℕ => (eta i + (k : ℚ) • psi i) ^ N_exp k).prod = 0 := by
  classical
  have hchoose : ∀ i : ι, ∃ (K_i : Finset ℕ) (e_lam_i e_psi_i : ℕ) (N_i : ℕ → ℕ),
      i ∈ F → (0 ∉ K_i ∧ (∀ k ∈ K_i, P k) ∧
        eta i * lam i ^ e_lam_i * psi i ^ e_psi_i *
          ((K_i.sort (· ≤ ·)).map fun k : ℕ => (eta i + (k : ℚ) • psi i) ^ N_i k).prod = 0) := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨K_i, h0, hP, el, ep, N_i, hmul⟩ := hword i hi
      exact ⟨K_i, el, ep, N_i, fun _ => ⟨h0, hP, hmul⟩⟩
    · exact ⟨∅, 0, 0, fun _ => 0, fun h => (hi h).elim⟩
  choose K_f el_f ep_f N_f hf using hchoose
  let K_set : Finset ℕ := F.biUnion K_f
  let e_lam : ℕ := F.sup el_f
  let e_psi : ℕ := F.sup ep_f
  let N_exp : ℕ → ℕ := fun k => F.sup (fun i => if k ∈ K_f i then N_f i k else 0)
  have h0 : 0 ∉ K_set := by
    simp only [K_set, Finset.mem_biUnion, not_exists, not_and]
    intro i hi h0i
    exact (hf i hi).1 h0i
  have hP : ∀ k ∈ K_set, P k := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp hk
    exact (hf i hi).2.1 k hki
  refine ⟨K_set, h0, hP, e_lam, e_psi, N_exp, fun i hi => ?_⟩
  let S : Subring (R i) := Subring.closure {eta i, psi i, lam i}
  have hScomm : ∀ u v : S, u * v = v * u := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    apply Subtype.ext
    change u * v = v * u
    have hgen : ∀ x ∈ ({eta i, psi i, lam i} : Set _),
        ∀ y ∈ ({eta i, psi i, lam i} : Set _), Commute x y := by
      intro x hx y hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact Commute.refl _
      · exact hcomm_ep i hi
      · exact hcomm_el i hi
      · exact (hcomm_ep i hi).symm
      · exact Commute.refl _
      · exact hcomm_pl i hi
      · exact (hcomm_el i hi).symm
      · exact (hcomm_pl i hi).symm
      · exact Commute.refl _
    have hleft : ∀ y ∈ ({eta i, psi i, lam i} : Set _), Commute u y := by
      intro y hy
      induction hu using Subring.closure_induction with
      | mem x hx => exact hgen x hx y hy
      | zero => exact Commute.zero_left y
      | one => exact Commute.one_left y
      | add _ _ _ _ ha hb => exact ha.add_left hb
      | neg _ _ ha => exact ha.neg_left
      | mul _ _ _ _ ha hb => exact ha.mul_left hb
    refine (?_ : Commute u v).eq
    induction hv using Subring.closure_induction with
    | mem y hy => exact hleft y hy
    | zero => exact Commute.zero_right u
    | one => exact Commute.one_right u
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | neg _ _ ha => exact ha.neg_right
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hScomm }
  let eS : S := ⟨eta i, Subring.subset_closure (by simp)⟩
  let pS : S := ⟨psi i, Subring.subset_closure (by simp)⟩
  let lS : S := ⟨lam i, Subring.subset_closure (by simp)⟩
  have hsort_coe : ∀ (T : Finset ℕ) (M : ℕ → ℕ),
      ((T.sort (· ≤ ·)).map fun k : ℕ => (eta i + (k : ℚ) • psi i) ^ M k).prod =
        ((∏ k ∈ T, (eS + (k : S) * pS) ^ M k : S) : R i) := by
    intro T M
    have h1 : (∏ k ∈ T, (eS + (k : S) * pS) ^ M k) =
        ((T.sort (· ≤ ·)).map fun k : ℕ => (eS + (k : S) * pS) ^ M k).prod := by
      have hnd : (T.sort (· ≤ ·)).Nodup := T.sort_nodup _
      rw [← List.prod_toFinset _ hnd]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext k
      simp
    rw [h1, SubmonoidClass.coe_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply]
    rw [SubmonoidClass.coe_pow]
    congr 1
    change eta i + (k : ℚ) • psi i = eta i + ((k : ℕ) : R i) * psi i
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  have hKi : K_f i ⊆ K_set := Finset.subset_biUnion_of_mem K_f hi
  have hel : el_f i ≤ e_lam := Finset.le_sup hi
  have hep : ep_f i ≤ e_psi := Finset.le_sup hi
  have hNle : ∀ k ∈ K_f i, N_f i k ≤ N_exp k := by
    intro k hk
    have hle := Finset.le_sup (f := fun j => if k ∈ K_f j then N_f j k else 0) hi
    rwa [ite_eq_left hk] at hle
  obtain ⟨dl, hdl⟩ := Nat.exists_eq_add_of_le hel
  obtain ⟨dp, hdp⟩ := Nat.exists_eq_add_of_le hep
  have hprod_split : (∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k) =
      (∏ k ∈ K_f i, (eS + (k : S) * pS) ^ N_f i k) *
        ((∏ k ∈ K_f i, (eS + (k : S) * pS) ^ (N_exp k - N_f i k)) *
          (∏ k ∈ K_set \ K_f i, (eS + (k : S) * pS) ^ N_exp k)) := by
    rw [← Finset.prod_sdiff hKi, mul_comm (∏ k ∈ K_set \ K_f i, _), ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [← pow_add, Nat.add_sub_of_le (hNle k hk)]
  have hSfac : eS * lS ^ e_lam * pS ^ e_psi * ∏ k ∈ K_set, (eS + (k : S) * pS) ^ N_exp k =
      (eS * lS ^ el_f i * pS ^ ep_f i * ∏ k ∈ K_f i, (eS + (k : S) * pS) ^ N_f i k) *
        (lS ^ dl * pS ^ dp *
          ((∏ k ∈ K_f i, (eS + (k : S) * pS) ^ (N_exp k - N_f i k)) *
            (∏ k ∈ K_set \ K_f i, (eS + (k : S) * pS) ^ N_exp k))) := by
    rw [hprod_split, hdl, hdp, pow_add, pow_add]
    ring
  have hfold_eq : ((eS * lS ^ el_f i * pS ^ ep_f i *
      ∏ k ∈ K_f i, (eS + (k : S) * pS) ^ N_f i k : S) : R i) = 0 := by
    have h := (hf i hi).2.2
    rw [hsort_coe (K_f i) (N_f i)] at h
    simpa only [Subring.coe_mul, SubmonoidClass.coe_pow] using h
  rw [hsort_coe K_set N_exp]
  have hcoe := congrArg (fun z : S => (z : R i)) hSfac
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow] at hcoe hfold_eq ⊢
  rw [hcoe, hfold_eq, zero_mul]

/-- Expand a factored contact-annihilating operator identity on the total rational Chow group of
a separated finite-type DM stack into a single-degree linear combination of iterated first Chern
operations `c₁(χ)^{e_lam} ∩ c₁(N)^{i(j)+1} ∩ c₁(L)^{k(j)} ∩ x = 0`. -/
theorem contact_chow_expansion_of_word {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (N L χ : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) N]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) χ]
    (K_set : Finset ℕ) (e_lam e_psi : ℕ) (N_exp : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e_psi *
        ∏ r ∈ K_set, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N_exp r :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j))
    (hdeg : ∀ j ∈ s, i j + k j = e_psi + ∑ r ∈ K_set, N_exp r)
    (eta_op psi_op lam_op : Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X)))
    (heta : ∀ d x, eta_op (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d x) =
      DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1) (firstChernChowOperation Y hY N d x))
    (hpsi : ∀ d x, psi_op (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d x) =
      DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1) (firstChernChowOperation Y hY L d x))
    (hlam : ∀ d x, lam_op (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d x) =
      DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1) (firstChernChowOperation Y hY χ d x))
    (hzero : eta_op * lam_op ^ e_lam * psi_op ^ e_psi *
      ((K_set.sort (· ≤ ·)).map fun r : ℕ => (eta_op + (r : ℚ) • psi_op) ^ N_exp r).prod = 0)
    (m : ℤ) (x : rationalChowGroup Y.X m) :
    let D := e_psi + ∑ r ∈ K_set, N_exp r
    ∑ j ∈ s.attach, (a j.1 : ℚ) • rationalChowReindex
        (show m - (k j.1 : ℤ) - ((i j.1 + 1 : ℕ) : ℤ) - (e_lam : ℤ) =
            m - ((e_lam + 1 + D : ℕ) : ℤ) by
          have hj := hdeg j.1 j.2
          omega)
        (firstChernChowOperationIter Y hY χ e_lam (m - (k j.1 : ℤ) - ((i j.1 + 1 : ℕ) : ℤ))
          (firstChernChowOperationIter Y hY N (i j.1 + 1) (m - (k j.1 : ℤ))
            (firstChernChowOperationIter Y hY L (k j.1) m x))) = 0 := by
  classical
  intro D
  have hcomm_ep : Commute eta_op psi_op := by
    apply LinearMap.ext; intro y
    refine directSum_eq_of_lof (eta_op * psi_op) (psi_op * eta_op) (fun d b => ?_) y
    simp only [mul_apply_eq_comp, heta, hpsi]
    exact congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1 - 1))
      (firstChernChowOperation_commutativity Y hY N L d b)
  have hcomm_el : Commute eta_op lam_op := by
    apply LinearMap.ext; intro y
    refine directSum_eq_of_lof (eta_op * lam_op) (lam_op * eta_op) (fun d b => ?_) y
    simp only [mul_apply_eq_comp, heta, hlam]
    exact congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1 - 1))
      (firstChernChowOperation_commutativity Y hY N χ d b)
  let S : Subring (Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X))) :=
    Subring.closure {eta_op, psi_op}
  have hScomm : ∀ u v : S, u * v = v * u := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    apply Subtype.ext
    change u * v = v * u
    have hgen : ∀ x ∈ ({eta_op, psi_op} : Set _), ∀ y ∈ ({eta_op, psi_op} : Set _),
        Commute x y := by
      intro x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Commute.refl _
      · exact hcomm_ep
      · exact hcomm_ep.symm
      · exact Commute.refl _
    have hleft : ∀ y ∈ ({eta_op, psi_op} : Set _), Commute u y := by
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
  let Φ : MvPolynomial Bool ℕ →+* S :=
    MvPolynomial.eval₂Hom (Nat.castRingHom S) (fun b : Bool => if b then eS else pS)
  have hΦ := congrArg (fun q : S => (q : Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X))))
    (congrArg Φ hnat)
  have hsort_coe : ((K_set.sort (· ≤ ·)).map fun r : ℕ => (eta_op + (r : ℚ) • psi_op) ^ N_exp r).prod =
      ((∏ r ∈ K_set, (eS + (r : S) * pS) ^ N_exp r : S) :
        Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X))) := by
    have h1 : (∏ r ∈ K_set, (eS + (r : S) * pS) ^ N_exp r) =
        ((K_set.sort (· ≤ ·)).map fun r : ℕ => (eS + (r : S) * pS) ^ N_exp r).prod := by
      have hnd : (K_set.sort (· ≤ ·)).Nodup := K_set.sort_nodup _
      rw [← List.prod_toFinset _ hnd]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext r
      simp
    rw [h1, SubmonoidClass.coe_list_prod, List.map_map]
    congr 1
  have hΦ_lhs : ((Φ (MvPolynomial.X false ^ e_psi *
      ∏ r ∈ K_set, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N_exp r) : S) :
      Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X))) =
      psi_op ^ e_psi *
        ((K_set.sort (· ≤ ·)).map fun r : ℕ => (eta_op + (r : ℚ) • psi_op) ^ N_exp r).prod := by
    rw [hsort_coe, map_mul, map_pow, map_prod, Subring.coe_mul, SubmonoidClass.coe_pow]
    congr 1
    · simp [Φ, pS]
    · congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [map_pow, map_add, nsmul_eq_mul, map_mul, map_natCast]
      simp [Φ]
  have hΦ_rhs : ((Φ (∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j)) : S) :
      Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X))) =
      ∑ j ∈ s, (a j : ℚ) • (eta_op ^ i j * psi_op ^ k j) := by
    rw [map_sum]
    change S.subtype.toAddMonoidHom (∑ j ∈ s, _) = _
    rw [map_sum S.subtype.toAddMonoidHom]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((Φ (a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j)) : S) :
      Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X))) = _
    rw [nsmul_eq_mul, map_mul, map_natCast, map_mul, map_pow, map_pow,
      Subring.coe_mul, Subring.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
    simp only [Φ, MvPolynomial.eval₂Hom_X', ↓reduceIte, Bool.false_eq_true]
    change ((a j : ℕ) : Module.End ℚ _) * (eta_op ^ i j * psi_op ^ k j) = _
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  have hexp : psi_op ^ e_psi *
      ((K_set.sort (· ≤ ·)).map fun r : ℕ => (eta_op + (r : ℚ) • psi_op) ^ N_exp r).prod =
      ∑ j ∈ s, (a j : ℚ) • (eta_op ^ i j * psi_op ^ k j) :=
    hΦ_lhs.symm.trans (hΦ.trans hΦ_rhs)
  have hsum_op : ∑ j ∈ s, (a j : ℚ) • (lam_op ^ e_lam * eta_op ^ (i j + 1) * psi_op ^ k j) = 0 := by
    have hmul : lam_op ^ e_lam * eta_op *
        (psi_op ^ e_psi *
          ((K_set.sort (· ≤ ·)).map fun r : ℕ => (eta_op + (r : ℚ) • psi_op) ^ N_exp r).prod) = 0 := by
      rw [← (hcomm_el.pow_right e_lam).eq, ← mul_assoc]
      simpa only [mul_assoc] using hzero
    rw [hexp, Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hmul
    rw [Algebra.mul_smul_comm, pow_succ']
    simp only [mul_assoc]
  have happ := LinearMap.congr_fun hsum_op (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m x)
  rw [LinearMap.zero_apply, LinearMap.sum_apply] at happ
  rw [← Finset.sum_attach s] at happ
  apply DirectSum.of_injective (β := rationalChowGroup Y.X) (m - ((e_lam + 1 + D : ℕ) : ℤ))
  rw [map_zero, map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans happ
  rw [LinearMap.smul_apply, ← DirectSum.lof_eq_of ℚ, map_smul]
  congr 1
  rw [DirectSum.lof_eq_of ℚ, directSum_of_rationalChowReindex, ← DirectSum.lof_eq_of ℚ]
  rw [firstChernChowOperationIter_lof Y hY χ lam_op hlam e_lam _ _,
    firstChernChowOperationIter_lof Y hY N eta_op heta (i j.1 + 1) _ _,
    firstChernChowOperationIter_lof Y hY L psi_op hpsi (k j.1) m x]
  simp only [mul_apply_eq_comp]

end HodgeAtoms.Stack
