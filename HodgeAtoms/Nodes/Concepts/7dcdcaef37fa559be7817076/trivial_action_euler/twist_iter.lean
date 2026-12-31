module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_top_chern_formula
import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inclusion of a single summand of the total rational Chow group of a stack in groupoids
is injective. -/
theorem lof_rationalChowGroup_injective {X : StackInGroupoids.{u}} (i : ℤ) :
    Function.Injective (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X d) i) := by
  intro x y h
  have h' := congrArg (fun z => DirectSum.component ℚ ℤ (fun d => rationalChowGroup X d) i z) h
  rwa [DirectSum.component.lof_self, DirectSum.component.lof_self] at h'

/-- A cast of a rational Chow class along an equality of degrees is absorbed by the inclusion
of the summand. -/
theorem lof_cast_rationalChowGroup {X : StackInGroupoids.{u}} {a b : ℤ} (h : a = b)
    (x : rationalChowGroup X a) :
    DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X d) b
        (cast (congrArg (rationalChowGroup X) h) x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X d) a x := by
  subst h
  rfl

/-- A reindexed rational Chow class inside a direct summand inclusion is the inclusion of the
class in the original degree. -/
theorem lof_rationalChowReindex {X : StackInGroupoids.{u}} {m n : ℤ} (h : m = n)
    (x : rationalChowGroup X m) :
    DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X d) n (rationalChowReindex (X := X) h x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X d) m x :=
  directSum_of_rationalChowReindex h x

/-- The total Chern operation of a rank-one module is the total extension of the first Chern
operation of its étale realization, and its iterates compute the iterated first Chern
operation on each homogeneous piece. -/
theorem chernOperationTotal_pow_apply {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (G : StackFiniteLocallyFreeModule Y.X)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = 1)
    [inst : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale G)]
    (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    ((chernOperationTotal Y hY G 1 hG 1) ^ e)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (e : ℤ))
        (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) e m γ) := by
  have hrank : ∀ (m' : ℤ) (x : rationalChowGroup Y.X m'),
      chernOperationsDMStacks Y hY G 1 hG 1 m' x =
        firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale G) m' x :=
    fun m' x => (chernOperationsDMStacks_rank_one Y hY G hG
      (stackFiniteLocallyFree_toEtale G) (Iso.refl _) m' x).1
  induction e generalizing m γ with
  | zero =>
      rw [pow_zero, one_apply_eq_self,
        firstChernChowOperationIter_zero Y hY (stackFiniteLocallyFree_toEtale G) m (by simp) γ]
      exact (lof_cast_rationalChowGroup (by simp : m = m - ((0 : ℕ) : ℤ)) γ).symm
  | succ e ih =>
      rw [pow_succ', mul_apply_eq_comp, ih m γ]
      rw [chernOperationTotal_lof]
      rw [hrank]
      rw [firstChernChowOperationIter_succ Y hY (stackFiniteLocallyFree_toEtale G) e m
        (by push_cast; omega) γ]
      exact (lof_cast_rationalChowGroup (by push_cast; omega) _).symm

/-- The Chern operations of a finite locally free module commute with the iterated first Chern
operation of a rank-one module. -/
theorem chernOperationsDMStacks_commute_firstChernChowOperationIter {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (F G : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = 1)
    [inst : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale G)]
    (j e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY F r hF j (m - (e : ℤ))
        (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) e m γ) =
      rationalChowReindex (X := Y.X)
          (by omega : (m - (j : ℤ)) - (e : ℤ) = m - (e : ℤ) - (j : ℤ))
        (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) e (m - (j : ℤ))
          (chernOperationsDMStacks Y hY F r hF j m γ)) := by
  let D := fun d : ℤ => rationalChowGroup Y.X d
  let C := chernOperationTotal Y hY F r hF j
  let T := chernOperationTotal Y hY G 1 hG 1
  have hcomm : Commute C T := chernOperationTotal_commute Y hY F G r 1 hF hG j 1
  have hpow : ∀ (x : DirectSum ℤ D), C ((T ^ e) x) = (T ^ e) (C x) := by
    intro x
    have h := (hcomm.pow_right e).eq
    exact congrArg (fun f : Module.End ℚ (DirectSum ℤ D) => f x) h
  have hmain := hpow (DirectSum.lof ℚ ℤ D m γ)
  rw [chernOperationTotal_pow_apply Y hY G hG e m γ] at hmain
  rw [chernOperationTotal_lof Y hY F r hF j (m - (e : ℤ))
      (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) e m γ)] at hmain
  rw [chernOperationTotal_lof Y hY F r hF j m γ] at hmain
  rw [chernOperationTotal_pow_apply Y hY G hG e (m - (j : ℤ))
      (chernOperationsDMStacks Y hY F r hF j m γ)] at hmain
  rw [← lof_rationalChowReindex (X := Y.X)
      (by omega : (m - (j : ℤ)) - (e : ℤ) = m - (e : ℤ) - (j : ℤ))
      (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) e (m - (j : ℤ))
        (chernOperationsDMStacks Y hY F r hF j m γ))] at hmain
  have h' := lof_rationalChowGroup_injective (X := Y.X) (m - (e : ℤ) - (j : ℤ)) hmain
  exact h'.trans (rationalChowReindex_eq_proof _ _ (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) e (m - (j : ℤ)) (chernOperationsDMStacks Y hY F r hF j m γ)))

/-- The Chern operations of a finite locally free module commute with the transport of Chow
classes along an equality of degrees. -/
theorem chernOperationsDMStacks_rationalChowReindex {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (j : ℕ) {m n : ℤ} (h : m = n) (γ : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY F r hF j n (rationalChowReindex (X := Y.X) h γ) =
      rationalChowReindex (X := Y.X) (congrArg (fun t => t - (j : ℤ)) h)
        (chernOperationsDMStacks Y hY F r hF j m γ) := by
  subst h
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl]

/-- The twist formula at a mixed quotient for the tensor product of a constant-rank module with
a rank-one module: the top Chern operation of `F ⊗ G` is the sum over `i` of the `(r - i)`-fold
first Chern operation of `G` applied after the `i`-th Chern operation of `F`. -/
theorem chernOperationsDMStacks_twist_rank_one {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (F G : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = 1)
    [inst : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale G)]
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY (stackFiniteLocallyFree_tensor F G) r
        (fun x t => stackFiniteLocallyFree_tensor_rank_one F G r hF hG x t) r m γ =
      ∑ i : Fin (r + 1),
        cast (congrArg (rationalChowGroup Y.X)
          (by have hi := i.isLt; omega :
            m - (i.val : ℤ) - ((r - i.val : ℕ) : ℤ) = m - (r : ℤ)))
          (firstChernChowOperationIter Y hY (stackFiniteLocallyFree_toEtale G) (r - i.val)
            (m - (i.val : ℤ)) (chernOperationsDMStacks Y hY F r hF i.val m γ)) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1 F G
  exact (chernOperationsPart3FTwistTopChernFormula (K := K) Y hY F r hF
    (stackFiniteLocallyFree_toEtale G)).2 (stackFiniteLocallyFree_tensor F G)
    (fun x t => stackFiniteLocallyFree_tensor_rank_one F G r hF hG x t) ⟨e⟩ m γ

end HodgeAtoms.Stack
