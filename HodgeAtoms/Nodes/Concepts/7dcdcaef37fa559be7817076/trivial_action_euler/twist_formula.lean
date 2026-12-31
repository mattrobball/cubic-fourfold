module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_lof_gen
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.BigOperators.Fin

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Iterated cap of a homogeneous equivariant class with the first equivariant Chern class of a
rank-one bundle `L`, computed at a good pair that is stable for all intermediate degrees. -/
theorem equivariantOpCap_chernClass_iterate
    (X : AffineEquivariantDMStack k r)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (hL : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (L.pullback x).rank t = 1)
    (i : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (bp : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    [inst : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))]
    (K : ℕ)
    (hv : X.toStackOver.chowDimension - (i - (K : ℤ)) < (bp.codim : ℤ))
    (y : EquivariantChowGroup X i) :
    ((equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
        equivariantOperationalChowClass_mem_ring X (1 : ℤ) (equivariantChowChernClass X L 1)⟩) ^ K)
        (inc[X, i] y) =
      inc[X, i - (K : ℤ)]
        ((equivariantChowEval X (i - (K : ℤ)) hX
            ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩).symm
          (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (by omega : i + bp.pair.dimension - r - (K : ℤ) =
              (i - (K : ℤ)) + bp.pair.dimension - r)
            (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action))
              ((X.comparisons i).mixedDM bp)
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
                (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))
              K (i + bp.pair.dimension - r)
              (equivariantChowEval X i hX bp y)))) := by
  classical
  induction K with
  | zero =>
    simp only [pow_zero]
    change (inc[X, i] y) = _
    let b2 : EdidinGrahamStablePair (K := k) r (i - ((0 : ℕ) : ℤ)) X.toStackOver.chowDimension :=
      ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩
    let e0 : rationalChowGroup (b2.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X
        ((i - ((0 : ℕ) : ℤ)) + b2.pair.dimension - r) =
        rationalChowGroup (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X
          (i + bp.pair.dimension - r) :=
      congrArg (rationalChowGroup (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
        (by omega : (i - ((0 : ℕ) : ℤ)) + bp.pair.dimension - r = i + bp.pair.dimension - r)
    erw [inc_eval_symm_cast_of_codim X hX (show i = i - ((0 : ℕ) : ℤ) by omega) bp b2
      rfl HEq.rfl HEq.rfl e0 _]
    congr 1
    apply (equivariantChowEval X i hX bp).injective
    rw [LinearEquiv.apply_symm_apply]
    have hzero : i + bp.pair.dimension - (r : ℤ) =
        i + bp.pair.dimension - (r : ℤ) - ((0 : ℕ) : ℤ) := by simp
    have hD : i + bp.pair.dimension - (r : ℤ) - ((0 : ℕ) : ℤ) =
        (i - ((0 : ℕ) : ℤ)) + bp.pair.dimension - (r : ℤ) := by omega
    rw [firstChernChowOperationIter_zero (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action))
      ((X.comparisons i).mixedDM bp)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))
      (i + bp.pair.dimension - r) hzero (equivariantChowEval X i hX bp y)]
    rw [cast_eq_rationalChowReindex hzero, rationalChowReindex_trans hzero hD]
    exact (rationalChowReindex_rfl (equivariantChowEval X i hX bp y)).symm.trans
      (cast_rationalChowReindex_of_eq e0 (hzero.trans hD) rfl
        (equivariantChowEval X i hX bp y)).symm
  | succ K ih =>
    simp only [pow_succ']
    change equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
        equivariantOperationalChowClass_mem_ring X (1 : ℤ) (equivariantChowChernClass X L 1)⟩
      (((equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
        equivariantOperationalChowClass_mem_ring X (1 : ℤ) (equivariantChowChernClass X L 1)⟩) ^ K)
        (inc[X, i] y)) = _
    have hvK : X.toStackOver.chowDimension - (i - (K : ℤ)) < (bp.codim : ℤ) := by
      have h1 : ((K : ℤ)) ≤ ((K + 1 : ℕ) : ℤ) := by push_cast; omega
      omega
    rw [ih hvK]
    let bpa : EdidinGrahamStablePair (K := k) r (i - (K : ℤ)) X.toStackOver.chowDimension :=
      ⟨bp.codim, hvK, bp.pair, bp.classifying, bp.classifies⟩
    let hM : IsSeparatedDMFiniteType (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) := (X.comparisons i).mixedDM bp
    let gam : rationalChowGroup (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X (i + bp.pair.dimension - r) := equivariantChowEval X i hX bp y
    let hK : i + bp.pair.dimension - r - (K : ℤ) = (i - (K : ℤ)) + bp.pair.dimension - r := by omega
    let gamK : EquivariantChowGroup X (i - (K : ℤ)) :=
      (equivariantChowEval X (i - (K : ℤ)) hX ⟨bp.codim, hvK, bp.pair, bp.classifying, bp.classifies⟩).symm (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X) hK
        (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) K (i + bp.pair.dimension - r) gam))
    have hvK1 : X.toStackOver.chowDimension - ((i - (K : ℤ)) - 1) < (bp.codim : ℤ) := by omega
    have hstep := equivariantOpCap_chernClass_lof_gen X L 1 1 hL (i - (K : ℤ)) hX bpa hvK1
      ((X.comparisons (i - (K : ℤ))).mixedDM bpa)
      (fun x t => stackFiniteLocallyFree_pullback_rank (bpa.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L 1 hL x t)
      (by omega : (i - (K : ℤ)) + bpa.pair.dimension - r - 1 =
        (i - (K : ℤ)) - 1 + bpa.pair.dimension - r)
      gamK
    rw [hstep]
    change inc[X, (i - (K : ℤ)) - 1]
        ((equivariantChowEval X ((i - (K : ℤ)) - 1) hX
            ⟨bp.codim, hvK1, bp.pair, bp.classifying, bp.classifies⟩).symm
          (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (by omega : (i - (K : ℤ)) + bp.pair.dimension - r - 1 =
              ((i - (K : ℤ)) - 1) + bp.pair.dimension - r)
            (chernOperationsDMStacks (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L) 1
              (fun x t => stackFiniteLocallyFree_pullback_rank (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L 1 hL x t) 1
              ((i - (K : ℤ)) + bp.pair.dimension - r)
              (equivariantChowEval X (i - (K : ℤ)) hX
                ⟨bp.codim, hvK, bp.pair, bp.classifying, bp.classifies⟩ gamK)))) =
      inc[X, i - ((K + 1 : ℕ) : ℤ)]
        ((equivariantChowEval X (i - ((K + 1 : ℕ) : ℤ)) hX
            ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩).symm
          (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (by omega : i + bp.pair.dimension - r - ((K + 1 : ℕ) : ℤ) =
              (i - ((K + 1 : ℕ) : ℤ)) + bp.pair.dimension - r)
            (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) (K + 1) (i + bp.pair.dimension - r) gam)))
    have hgam : equivariantChowEval X (i - (K : ℤ)) hX
        ⟨bp.codim, hvK, bp.pair, bp.classifying, bp.classifies⟩ gamK =
        rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X) hK
          (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
              (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))
            K (i + bp.pair.dimension - r) gam) := by
      dsimp only [gamK]
      exact LinearEquiv.apply_symm_apply _ _
    rw [hgam]
    rw [(chernOperationsDMStacks_rank_one (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)
      (fun x t => stackFiniteLocallyFree_pullback_rank (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L 1 hL x t) (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))
      (Iso.refl (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))) ((i - (K : ℤ)) + bp.pair.dimension - r)
      (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X) hK
        (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) K (i + bp.pair.dimension - r) gam))).1]
    rw [firstChernChowOperation_reindex (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) hK
      (by omega : i + bp.pair.dimension - r - (K : ℤ) - 1 =
        (i - (K : ℤ)) + bp.pair.dimension - r - 1)
      (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) K (i + bp.pair.dimension - r) gam)]
    rw [rationalChowReindex_trans]
    let hs : i + bp.pair.dimension - r - (K : ℤ) - 1 =
        i + bp.pair.dimension - r - ((K + 1 : ℕ) : ℤ) := by push_cast; omega
    let e : rationalChowGroup (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X (((i - (K : ℤ)) - 1) + bp.pair.dimension - r) =
        rationalChowGroup (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X ((i - ((K + 1 : ℕ) : ℤ)) + bp.pair.dimension - r) :=
      congrArg (rationalChowGroup (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
        (by omega : ((i - (K : ℤ)) - 1) + bp.pair.dimension - r =
          (i - ((K + 1 : ℕ) : ℤ)) + bp.pair.dimension - r)
    let W₀ := firstChernChowOperation (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) (i + bp.pair.dimension - r - (K : ℤ))
      (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) K (i + bp.pair.dimension - r) gam)
    let hA : i + bp.pair.dimension - r - (K : ℤ) - 1 =
        ((i - (K : ℤ)) - 1) + bp.pair.dimension - r := by omega
    let hB : i + bp.pair.dimension - r - ((K + 1 : ℕ) : ℤ) =
        (i - ((K + 1 : ℕ) : ℤ)) + bp.pair.dimension - r := by omega
    let h3 : i + bp.pair.dimension - r - (K : ℤ) - 1 =
        (i - ((K + 1 : ℕ) : ℤ)) + bp.pair.dimension - r := by omega
    have hWR : cast e (rationalChowReindex
        (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X) hA W₀) =
        rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
          hB (firstChernChowOperationIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) (K + 1) (i + bp.pair.dimension - r) gam) := by
      rw [firstChernChowOperationIter_succ (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)) hM (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) K (i + bp.pair.dimension - r) hs gam]
      rw [cast_eq_rationalChowReindex hs, rationalChowReindex_trans hs hB]
      rw [cast_rationalChowReindex_of_eq e hA h3 W₀]
    erw [inc_eval_symm_cast_of_codim X hX (by omega : i - ((K + 1 : ℕ) : ℤ) = (i - (K : ℤ)) - 1)
      ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩
      ⟨bp.codim, hvK1, bp.pair, bp.classifying, bp.classifies⟩ rfl HEq.rfl HEq.rfl e
      (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
        hA W₀)]
    refine congrArg (inc[X, i - ((K + 1 : ℕ) : ℤ)]) ?_
    refine congrArg (fun z => (equivariantChowEval X (i - ((K + 1 : ℕ) : ℤ)) hX
      ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩).symm z) ?_
    exact hWR

end HodgeAtoms.Stack
