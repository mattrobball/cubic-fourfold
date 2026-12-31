module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_lof_gen
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_formula
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fintype.BigOperators

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A composite of two casts of rational Chow classes is the cast along the composite degree
equality. -/
theorem cast_rationalChowGroup_trans {X : StackInGroupoids.{u}} {a b c : ℤ} (h1 : a = b) (h2 : b = c)
    (x : rationalChowGroup X a) :
    cast (congrArg (rationalChowGroup X) h2) (cast (congrArg (rationalChowGroup X) h1) x) =
      cast (congrArg (rationalChowGroup X) (h1.trans h2)) x := by
  rw [← rationalChowReindex_apply h1, ← rationalChowReindex_apply h2,
    ← rationalChowReindex_apply (h1.trans h2), rationalChowReindex_trans]

/-- A cast of a reindexed rational Chow class is the reindexing along the composite degree
equality. -/
theorem cast_rationalChowReindex {X : StackInGroupoids.{u}} {a b c : ℤ} (e : b = c)
    (h1 : a = b) (h2 : a = c) (x : rationalChowGroup X a) :
    cast (congrArg (rationalChowGroup X) e) (rationalChowReindex (X := X) h1 x) =
      rationalChowReindex (X := X) h2 x := by
  rw [rationalChowReindex_apply h1, rationalChowReindex_apply h2]
  rw [cast_rationalChowGroup_trans h1 e x]

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- For a fixed class in one degree, the `j`-th summand of the twist formula for the top
Chern cap. -/
theorem equivariantOpCap_chernCap_tensor_line_term
    (X : AffineEquivariantDMStack k r)
    (V L : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (d : ℕ)
    (hV : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (V.pullback x).rank t = d)
    (hL : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (L.pullback x).rank t = 1)
    (i : ℤ) (γ₀ : EquivariantChowGroup X i)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (bp : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    [instLm : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))]
    (hc : X.toStackOver.chowDimension - i + (d : ℤ) < (bp.codim : ℤ))
    (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
    (equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
        equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
      (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
        equivariantOperationalChowClass_mem_ring X (1 : ℤ)
          (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀) =
    inc[X, i - (d : ℤ)]
      ((equivariantChowEval X (i - (d : ℤ)) hX
        ⟨bp.codim, (by omega : X.toStackOver.chowDimension - (i - (d : ℤ)) < (bp.codim : ℤ)),
          bp.pair, bp.classifying, bp.classifies⟩).symm
        (if hj' : j < d + 1 then
          rationalChowReindex
            (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (by omega : ((i + bp.pair.dimension - (r : ℤ)) - (j : ℤ)) -
                ((d - j : ℕ) : ℤ) =
              (i - (d : ℤ)) + bp.pair.dimension - (r : ℤ))
            (firstChernChowOperationIter
              (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action))
              ((X.comparisons i).mixedDM bp)
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
                (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L))
              (d - j) ((i + bp.pair.dimension - (r : ℤ)) - (j : ℤ))
              (chernOperationsDMStacks
                (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action))
                ((X.comparisons i).mixedDM bp)
                (stackFiniteLocallyFree_pullback
                  (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left V)
                d
                (fun x t => stackFiniteLocallyFree_pullback_rank
                  (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left V d hV x t)
                j (i + bp.pair.dimension - (r : ℤ))
                (equivariantChowEval X i hX bp γ₀)))
        else 0)) := by
  classical
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let dchow := X.toStackOver.chowDimension
  let c : ℕ := bp.codim
  have hcbig : dchow - i + (d : ℤ) < (c : ℤ) := by
    dsimp only [dchow, c]
    exact hc
  let qF := stackActionQuotientForget Tgrp X.stack X.action
  let M := bp.mixed qF
  let hM : IsSeparatedDMFiniteType M := (X.comparisons i).mixedDM bp
  let p := (bp.toQuotient qF).left
  let pV := stackFiniteLocallyFree_pullback p V
  let pL := stackFiniteLocallyFree_pullback p L
  let hrankV : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pV.pullback x).rank t = d :=
    fun x t => stackFiniteLocallyFree_pullback_rank p V d hV x t
  let hrankL : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pL.pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_pullback_rank p L 1 hL x t
  let Lm := stackFiniteLocallyFree_toEtale pL
  haveI hLmInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) Lm :=
    etaleModuleHasRank_one_isInvertible Lm (stackFiniteLocallyFree_toEtale_hasRank hM.1 pL 1 hrankL)
  haveI hLmInv_pL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale pL) :=
    hLmInv
  haveI hLmInv' : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) :=
    hLmInv
  let t : ℤ := i + bp.pair.dimension - r
  let gam : rationalChowGroup M.X (i + bp.pair.dimension - r) := equivariantChowEval X i hX bp γ₀
  let bF : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) X.toStackOver.chowDimension :=
    ⟨bp.codim, (by omega : dchow - (i - (d : ℤ)) < (c : ℤ)),
      bp.pair, bp.classifying, bp.classifies⟩
  let evF := equivariantChowEval X (i - (d : ℤ)) hX bF
  let capTerm : ℕ → rationalChowGroup M.X ((i - (d : ℤ)) + bp.pair.dimension - r) := fun j =>
    if hj : j < d + 1 then
      rationalChowReindex (X := M.X)
        (by omega : (t - (j : ℤ)) - ((d - j : ℕ) : ℤ) =
          (i - (d : ℤ)) + bp.pair.dimension - r)
        (firstChernChowOperationIter M hM Lm (d - j) (t - (j : ℤ))
          (chernOperationsDMStacks M hM pV d hrankV j t gam))
    else 0
  change (equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
        equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
      (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
        equivariantOperationalChowClass_mem_ring X (1 : ℤ)
          (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀) =
    inc[X, i - (d : ℤ)] (evF.symm (capTerm j))
  change equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
        equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩
      (((equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
        equivariantOperationalChowClass_mem_ring X (1 : ℤ)
          (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀)) =
    inc[X, i - (d : ℤ)] (evF.symm (capTerm j))
  have hvj : dchow - (i - ((d - j : ℕ) : ℤ)) < (c : ℤ) := by
    have h1 : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by omega
    omega
  rw [equivariantOpCap_chernClass_iterate X L hL i hX bp (d - j) hvj γ₀]
  let vj : ℤ := i - ((d - j : ℕ) : ℤ)
  let hKj : t - ((d - j : ℕ) : ℤ) = vj + bp.pair.dimension - r := by omega
  let zj := firstChernChowOperationIter M hM Lm (d - j) t gam
  let yj : EquivariantChowGroup X vj :=
    (equivariantChowEval X vj hX
      ⟨bp.codim, hvj, bp.pair, bp.classifying, bp.classifies⟩).symm
      (rationalChowReindex (X := M.X) hKj zj)
  have hstep : equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
        equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩
        (inc[X, vj] yj) =
      inc[X, vj - (j : ℤ)]
        ((equivariantChowEval X (vj - (j : ℤ)) hX
            ⟨bp.codim, (by omega : dchow - (vj - (j : ℤ)) < (c : ℤ)),
              bp.pair, bp.classifying, bp.classifies⟩).symm
          (rationalChowReindex (X := M.X)
            (by omega : vj + bp.pair.dimension - r - (j : ℤ) =
              vj - (j : ℤ) + bp.pair.dimension - r)
            (chernOperationsDMStacks M hM pV d hrankV j (vj + bp.pair.dimension - r)
              (equivariantChowEval X vj hX
                ⟨bp.codim, hvj, bp.pair, bp.classifying, bp.classifies⟩ yj)))) :=
    equivariantOpCap_chernClass_lof_gen X V d j hV vj hX
      ⟨bp.codim, hvj, bp.pair, bp.classifying, bp.classifies⟩
      (by omega : dchow - (vj - (j : ℤ)) < (c : ℤ)) hM hrankV
      (by omega : vj + bp.pair.dimension - r - (j : ℤ) =
        vj - (j : ℤ) + bp.pair.dimension - r) yj
  refine hstep.trans ?_
  have hyj : equivariantChowEval X vj hX
      ⟨bp.codim, hvj, bp.pair, bp.classifying, bp.classifies⟩ yj =
      rationalChowReindex (X := M.X) hKj zj := by
    dsimp only [yj]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hyj]
  rw [chernOperationsDMStacks_rationalChowReindex M hM pV d hrankV j hKj zj]
  rw [rationalChowReindex_trans]
  dsimp only [zj]
  have hcomm : chernOperationsDMStacks M hM pV d hrankV j (t - ((d - j : ℕ) : ℤ))
        (firstChernChowOperationIter M hM Lm (d - j) t gam) =
      rationalChowReindex (X := M.X)
        (by omega : (t - (j : ℤ)) - ((d - j : ℕ) : ℤ) =
          t - ((d - j : ℕ) : ℤ) - (j : ℤ))
        (firstChernChowOperationIter M hM Lm (d - j) (t - (j : ℤ))
          (chernOperationsDMStacks M hM pV d hrankV j t gam)) :=
    chernOperationsDMStacks_commute_firstChernChowOperationIter (inst := hLmInv)
      M hM pV pL d hrankV hrankL j (d - j) t gam
  rw [hcomm]
  rw [rationalChowReindex_trans]
  let b2 : EdidinGrahamStablePair (K := k) r (vj - (j : ℤ)) X.toStackOver.chowDimension :=
    ⟨bp.codim, (by omega : dchow - (vj - (j : ℤ)) < (c : ℤ)),
      bp.pair, bp.classifying, bp.classifies⟩
  let e : rationalChowGroup (b2.mixed qF).X ((vj - (j : ℤ)) + b2.pair.dimension - r) =
      rationalChowGroup (bF.mixed qF).X ((i - (d : ℤ)) + bF.pair.dimension - r) :=
    congrArg (rationalChowGroup M.X)
      (by omega : (vj - (j : ℤ)) + bp.pair.dimension - r =
        (i - (d : ℤ)) + bp.pair.dimension - r)
  erw [inc_eval_symm_cast_of_codim X hX (by omega : i - (d : ℤ) = vj - (j : ℤ)) bF b2
    rfl HEq.rfl HEq.rfl e _]
  congr 1
  congr 1
  dsimp only [capTerm]
  rw [dif_pos (Finset.mem_range.mp hj)]
  exact cast_rationalChowReindex_of_eq e
    ((by omega : (t - (j : ℤ)) - ((d - j : ℕ) : ℤ) =
        t - ((d - j : ℕ) : ℤ) - (j : ℤ)).trans
      ((congrArg (fun z : ℤ => z - (j : ℤ)) hKj).trans
        (by omega : vj + bp.pair.dimension - r - (j : ℤ) =
          vj - (j : ℤ) + bp.pair.dimension - r)))
    (by omega : (t - (j : ℤ)) - ((d - j : ℕ) : ℤ) =
      (i - (d : ℤ)) + bp.pair.dimension - r)
    (firstChernChowOperationIter M hM Lm (d - j) (t - (j : ℤ))
      (chernOperationsDMStacks M hM pV d hrankV j t gam))

/-- The cap with the top Chern class of `V ⊗ L` on total equivariant Chow homology equals the
sum over `j` of the `j`-th Chern cap of `V` composed with the `(d - j)`-th power of the first
Chern cap of `L`, for a bundle `V` of rank `d` and a line bundle `L` on the action quotient. -/
theorem equivariantOpCap_chernCap_tensor_line
    (X : AffineEquivariantDMStack k r)
    (V L : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (d : ℕ)
    (hV : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (V.pullback x).rank t = d)
    (hL : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (L.pullback x).rank t = 1) :
    equivariantOpCap X ⟨(equivariantChowChernClass X (stackFiniteLocallyFree_tensor V L) d).val,
        equivariantOperationalChowClass_mem_ring X (d : ℤ)
          (equivariantChowChernClass X (stackFiniteLocallyFree_tensor V L) d)⟩ =
      ∑ j ∈ Finset.range (d + 1),
        equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩) ^ (d - j) := by
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro γ₀
  change equivariantOpCap X ⟨(equivariantChowChernClass X (stackFiniteLocallyFree_tensor V L) d).val,
      equivariantOperationalChowClass_mem_ring X (d : ℤ)
        (equivariantChowChernClass X (stackFiniteLocallyFree_tensor V L) d)⟩ (inc[X, i] γ₀) =
    (∑ j ∈ Finset.range (d + 1),
        equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀)
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  · let qF := stackActionQuotientForget Tgrp X.stack X.action
    let dchow := X.toStackOver.chowDimension
    let c : ℕ := (max (dchow - i) (dchow - i + d) + 1).toNat
    have hc0 : dchow - i < (c : ℤ) := by omega
    have hcbig : dchow - i + (d : ℤ) < (c : ℤ) := by omega
    let bp : EdidinGrahamStablePair (K := k) r i dchow := mkStandardStablePair i dchow c hc0
    let M := bp.mixed qF
    let hM : IsSeparatedDMFiniteType M := (X.comparisons i).mixedDM bp
    let p := (bp.toQuotient qF).left
    let pV := stackFiniteLocallyFree_pullback p V
    let pL := stackFiniteLocallyFree_pullback p L
    let pE := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_tensor V L)
    have hVt : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base), ((stackFiniteLocallyFree_tensor V L).pullback x).rank t = d :=
      fun x t => stackFiniteLocallyFree_tensor_rank_one V L d hV hL x t
    have hrankV : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (pV.pullback x).rank t = d :=
      fun x t => stackFiniteLocallyFree_pullback_rank p V d hV x t
    have hrankL : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (pL.pullback x).rank t = 1 :=
      fun x t => stackFiniteLocallyFree_pullback_rank p L 1 hL x t
    have hrankE : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (pE.pullback x).rank t = d :=
      fun x t => stackFiniteLocallyFree_pullback_rank p _ d hVt x t
    let Lm := stackFiniteLocallyFree_toEtale pL
    haveI hLmInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M.X.toSchPseudofunctor) Lm :=
      etaleModuleHasRank_one_isInvertible Lm (stackFiniteLocallyFree_toEtale_hasRank hM.1 pL 1 hrankL)
    haveI hLmInv_pL : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale pL) :=
      hLmInv
    haveI hLmInv' : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf
          (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left L)) :=
      hLmInv
    let t : ℤ := i + bp.pair.dimension - r
    let gam : rationalChowGroup M.X (i + bp.pair.dimension - r) := equivariantChowEval X i hX bp γ₀
    let bF : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) X.toStackOver.chowDimension :=
      ⟨bp.codim, (by omega : dchow - (i - (d : ℤ)) < (c : ℤ)),
        bp.pair, bp.classifying, bp.classifies⟩
    let evF := equivariantChowEval X (i - (d : ℤ)) hX bF
    have hLHS : equivariantOpCap X ⟨(equivariantChowChernClass X
          (stackFiniteLocallyFree_tensor V L) d).val,
          equivariantOperationalChowClass_mem_ring X (d : ℤ)
            (equivariantChowChernClass X (stackFiniteLocallyFree_tensor V L) d)⟩ (inc[X, i] γ₀) =
        inc[X, i - (d : ℤ)]
          (evF.symm
            (rationalChowReindex (X := M.X)
              (by omega : i + bp.pair.dimension - r - (d : ℤ) =
                (i - (d : ℤ)) + bp.pair.dimension - r)
              (chernOperationsDMStacks M hM pE d hrankE d t gam))) :=
      equivariantOpCap_chernClass_lof_gen X (stackFiniteLocallyFree_tensor V L) d d hVt i hX bp
        (by omega : dchow - (i - (d : ℤ)) < (c : ℤ)) hM hrankE
        (by omega : i + bp.pair.dimension - r - (d : ℤ) =
          i - (d : ℤ) + bp.pair.dimension - r) γ₀
    let capTerm : ℕ → rationalChowGroup M.X ((i - (d : ℤ)) + bp.pair.dimension - r) := fun j =>
      if hj : j < d + 1 then
        rationalChowReindex (X := M.X)
          (by omega : (t - (j : ℤ)) - ((d - j : ℕ) : ℤ) =
            (i - (d : ℤ)) + bp.pair.dimension - r)
          (firstChernChowOperationIter M hM Lm (d - j) (t - (j : ℤ))
            (chernOperationsDMStacks M hM pV d hrankV j t gam))
      else 0
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀) =
        inc[X, i - (d : ℤ)] (evF.symm (capTerm j)) := by
      intro j hj
      have hc' : X.toStackOver.chowDimension - i + (d : ℤ) < (bp.codim : ℤ) := hcbig
      exact equivariantOpCap_chernCap_tensor_line_term X V L d hV hL (instLm := hLmInv') i γ₀ hX bp hc' j hj
    have hsum : (∑ j ∈ Finset.range (d + 1),
          inc[X, i - (d : ℤ)] (evF.symm (capTerm j))) =
        inc[X, i - (d : ℤ)] (evF.symm (∑ j ∈ Finset.range (d + 1), capTerm j)) := by
      rw [← map_sum]
      congr 1
      exact (map_sum evF.symm.toLinearMap capTerm (Finset.range (d + 1))).symm
    rw [hLHS]
    have happly : (∑ j ∈ Finset.range (d + 1),
        equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀) =
        ∑ j ∈ Finset.range (d + 1),
          (equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
              equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
            (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
              equivariantOperationalChowClass_mem_ring X (1 : ℤ)
                (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀) :=
      LinearMap.sum_apply (Finset.range (d + 1))
        (fun j => equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
            equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩ *
          (equivariantOpCap X ⟨(equivariantChowChernClass X L 1).val,
            equivariantOperationalChowClass_mem_ring X (1 : ℤ)
              (equivariantChowChernClass X L 1)⟩) ^ (d - j)) (inc[X, i] γ₀)
    rw [happly, Finset.sum_congr rfl hterm]
    have hinner : rationalChowReindex (X := M.X)
        (by omega : i + bp.pair.dimension - r - (d : ℤ) =
          (i - (d : ℤ)) + bp.pair.dimension - r)
        (chernOperationsDMStacks M hM pE d hrankE d t gam) =
        ∑ j ∈ Finset.range (d + 1), capTerm j := by
      obtain ⟨eT⟩ := stackFiniteLocallyFree_pullback_tensor_toEtale_iso' p V L
      rw [chernOperationsDMStacks_eq_of_toEtale_iso M hM pE
        (stackFiniteLocallyFree_tensor pV pL) d hrankE
        (fun x t => stackFiniteLocallyFree_tensor_rank_one pV pL d hrankV hrankL x t) eT]
      rw [chernOperationsDMStacks_twist_rank_one M hM pV pL d hrankV hrankL t gam]
      rw [map_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun j => capTerm j) (d + 1)]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [capTerm]
      rw [dif_pos j.isLt]
      let hcast : t - (j : ℤ) - ((d - j : ℕ) : ℤ) = t - (d : ℤ) := by omega
      let hOuter : t - (d : ℤ) = (i - (d : ℤ)) + bp.pair.dimension - r := by omega
      let hCap : t - (j : ℤ) - ((d - j : ℕ) : ℤ) =
          (i - (d : ℤ)) + bp.pair.dimension - r := by omega
      let inner := firstChernChowOperationIter M hM Lm (d - j) (t - (j : ℤ))
        (chernOperationsDMStacks M hM pV d hrankV j t gam)
      exact (congrArg (rationalChowReindex (X := M.X) hOuter)
          (cast_eq_rationalChowReindex hcast inner)).trans
        ((rationalChowReindex_trans hcast hOuter inner).trans
          (rationalChowReindex_eq_proof (hcast.trans hOuter) hCap inner))
    exact (congrArg (fun z => inc[X, i - (d : ℤ)] (evF.symm z)) hinner).trans hsum.symm
  · haveI hsub : Subsingleton (EquivariantChowGroup X i) :=
      equivariantChowGroup_subsingleton X i hX
    have hgam : γ₀ = 0 :=
      @Subsingleton.elim (EquivariantChowGroup X i) hsub γ₀ 0
    subst hgam
    have h0 : (inc[X, i] (0 : EquivariantChowGroup X i)) = 0 :=
      map_zero (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i)
    rw [h0]
    erw [map_zero]
    erw [map_zero]

end HodgeAtoms.Stack
