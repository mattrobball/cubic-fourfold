module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_lof_gen
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_main
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" =>
  DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Iterated `j`-th Chern operation on the rational Chow groups of a separated finite-type
stack: on degree `m` it applies the `j`-th Chern operation `N` times and then reindexes to
degree `m - N * j`. -/
def chernOpsIter {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) :
    ∀ (N : ℕ) (m : ℤ),
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (N : ℤ) * (j : ℤ))
  | 0, m => rationalChowReindex (X := Y.X) (by ring)
  | N + 1, m =>
      (rationalChowReindex (X := Y.X)
        (by push_cast; ring :
          m - (N : ℤ) * (j : ℤ) - (j : ℤ) = m - ((N + 1 : ℕ) : ℤ) * (j : ℤ))).comp
        ((chernOperationsDMStacks Y hY F r hF j
            (m - (N : ℤ) * (j : ℤ))).comp (chernOpsIter Y hY F r hF j N m))

/-- The `N`-th power of the total `j`-th Chern operation on the total rational Chow module
is computed on each homogeneous piece by `chernOpsIter`. -/
theorem chernOperationTotal_pow_apply_general
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r j N : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (z : rationalChowGroup Y.X m) :
    ((chernOperationTotal Y hY F r hF j) ^ N)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m z) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (N : ℤ) * (j : ℤ))
        (chernOpsIter Y hY F r hF j N m z) := by
  induction N generalizing m z with
  | zero =>
      rw [pow_zero, one_apply_eq_self]
      exact (lof_rationalChowReindex (X := Y.X) (by ring : m = m - (0 : ℤ) * (j : ℤ))
        z).symm
  | succ N ih =>
      rw [pow_succ', mul_apply_eq_comp, ih m z]
      rw [chernOperationTotal_lof]
      change DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
            (m - (N : ℤ) * (j : ℤ) - (j : ℤ))
            (chernOperationsDMStacks Y hY F r hF j (m - (N : ℤ) * (j : ℤ))
              (chernOpsIter Y hY F r hF j N m z)) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
            (m - ((N + 1 : ℕ) : ℤ) * (j : ℤ))
            (chernOpsIter Y hY F r hF j (N + 1) m z)
      rw [chernOpsIter]
      exact (lof_rationalChowReindex (X := Y.X)
        (by push_cast; ring :
          m - (N : ℤ) * (j : ℤ) - (j : ℤ) = m - ((N + 1 : ℕ) : ℤ) * (j : ℤ))
        (chernOperationsDMStacks Y hY F r hF j (m - (N : ℤ) * (j : ℤ))
          (chernOpsIter Y hY F r hF j N m z))).symm

/-- Iterated cap by the `j`-th equivariant Chern class of a constant-rank bundle, computed at
one stable pair that is stable for all intermediate degrees. -/
theorem equivariantOpCap_chernClass_iterate_gen
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (d j : ℕ)
    (hV : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (V.pullback x).rank t = d)
    (i : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (bp : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    (K : ℕ)
    (hv : X.toStackOver.chowDimension - (i - (K : ℤ) * (j : ℤ)) < (bp.codim : ℤ))
    (y : EquivariantChowGroup X i) :
    ((equivariantOpCap X ⟨(equivariantChowChernClass X V j).val,
        equivariantOperationalChowClass_mem_ring X (j : ℤ)
          (equivariantChowChernClass X V j)⟩) ^ K)
        (inc[X, i] y) =
      inc[X, i - (K : ℤ) * (j : ℤ)]
        ((equivariantChowEval X (i - (K : ℤ) * (j : ℤ)) hX
            ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩).symm
          (rationalChowReindex (X := (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X)
            (by ring : i + bp.pair.dimension - r - (K : ℤ) * (j : ℤ) =
              (i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r)
            (chernOpsIter (bp.mixed (stackActionQuotientForget Tgrp X.stack X.action))
              ((X.comparisons i).mixedDM bp)
              (stackFiniteLocallyFree_pullback
                (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left V)
              d
              (fun x t => hV ((Pseudofunctor.CoGrothendieck.map
                (bp.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left).obj x) t)
              j K (i + bp.pair.dimension - r)
              (equivariantChowEval X i hX bp y)))) := by
  classical
  let q := stackActionQuotientForget Tgrp X.stack X.action
  let M := bp.mixed q
  let hM : IsSeparatedDMFiniteType M := (X.comparisons i).mixedDM bp
  let W := stackFiniteLocallyFree_pullback (bp.toQuotient q).left V
  let hW : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (W.pullback x).rank t = d := fun x t =>
    hV ((Pseudofunctor.CoGrothendieck.map (bp.toQuotient q).left).obj x) t
  let c : equivariantOperationalChowRing X :=
    ⟨(equivariantChowChernClass X V j).val,
      equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X V j)⟩
  change ((equivariantOpCap X c) ^ K) (inc[X, i] y) =
    inc[X, i - (K : ℤ) * (j : ℤ)]
      ((equivariantChowEval X (i - (K : ℤ) * (j : ℤ)) hX
          ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩).symm
        (rationalChowReindex (X := M.X)
          (by ring : i + bp.pair.dimension - r - (K : ℤ) * (j : ℤ) =
            (i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r)
          (chernOpsIter M hM W d hW j K (i + bp.pair.dimension - r)
            (equivariantChowEval X i hX bp y))))
  induction K with
  | zero =>
      simp only [pow_zero]
      change (inc[X, i] y) = _
      let b2 : EdidinGrahamStablePair (K := k) r (i - ((0 : ℕ) : ℤ) * (j : ℤ))
          X.toStackOver.chowDimension :=
        ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩
      let m0 : ℤ := i + bp.pair.dimension - r
      let h0 : m0 = m0 - ((0 : ℕ) : ℤ) * (j : ℤ) := by ring
      let hchern : m0 - ((0 : ℕ) : ℤ) * (j : ℤ) =
          (i - ((0 : ℕ) : ℤ) * (j : ℤ)) + bp.pair.dimension - r := by ring
      let e0 : rationalChowGroup M.X ((i - ((0 : ℕ) : ℤ) * (j : ℤ)) +
            bp.pair.dimension - r) =
          rationalChowGroup M.X (i + bp.pair.dimension - r) :=
        congrArg (rationalChowGroup M.X)
          (by ring : (i - ((0 : ℕ) : ℤ) * (j : ℤ)) + bp.pair.dimension - r =
            i + bp.pair.dimension - r)
      let w2 : rationalChowGroup M.X ((i - ((0 : ℕ) : ℤ) * (j : ℤ)) +
            bp.pair.dimension - r) :=
        rationalChowReindex (X := M.X) hchern
          (chernOpsIter M hM W d hW j 0 m0 (equivariantChowEval X i hX bp y))
      erw [inc_eval_symm_cast_of_codim X hX
        (show i = i - ((0 : ℕ) : ℤ) * (j : ℤ) by ring) bp b2 rfl HEq.rfl HEq.rfl e0 w2]
      refine congrArg (inc[X, i]) ?_
      apply (equivariantChowEval X i hX bp).injective
      rw [LinearEquiv.apply_symm_apply]
      change equivariantChowEval X i hX bp y = cast e0 w2
      dsimp only [w2, hchern, chernOpsIter]
      rw [rationalChowReindex_trans_apply h0 hchern]
      rw [cast_rationalChowReindex_of_eq e0 (h0.trans hchern)
        (by ring : m0 = i + bp.pair.dimension - r)
        (equivariantChowEval X i hX bp y)]
      exact ((rationalChowReindex_eq_proof _ rfl _).trans
        (rationalChowReindex_rfl _)).symm
  | succ K ih =>
      simp only [pow_succ']
      change equivariantOpCap X c
          (((equivariantOpCap X c) ^ K) (inc[X, i] y)) = _
      have hvK : X.toStackOver.chowDimension -
          (i - (K : ℤ) * (j : ℤ)) < (bp.codim : ℤ) := by
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
        push_cast at hv
        nlinarith
      rw [ih hvK]
      let bpa : EdidinGrahamStablePair (K := k) r (i - (K : ℤ) * (j : ℤ))
          X.toStackOver.chowDimension :=
        ⟨bp.codim, hvK, bp.pair, bp.classifying, bp.classifies⟩
      let hK : i + bp.pair.dimension - r - (K : ℤ) * (j : ℤ) =
          (i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r := by ring
      let gam : rationalChowGroup M.X (i + bp.pair.dimension - r) :=
        equivariantChowEval X i hX bp y
      let gamK : EquivariantChowGroup X (i - (K : ℤ) * (j : ℤ)) :=
        (equivariantChowEval X (i - (K : ℤ) * (j : ℤ)) hX bpa).symm
          (rationalChowReindex (X := M.X) hK
            (chernOpsIter M hM W d hW j K (i + bp.pair.dimension - r) gam))
      have hvK1 : X.toStackOver.chowDimension -
          ((i - (K : ℤ) * (j : ℤ)) - (j : ℤ)) < (bp.codim : ℤ) := by
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
        push_cast at hv
        nlinarith
      have hstep := equivariantOpCap_chernClass_lof_gen X V d j hV
        (i - (K : ℤ) * (j : ℤ)) hX bpa hvK1
        ((X.comparisons (i - (K : ℤ) * (j : ℤ))).mixedDM bpa)
        (fun x t => hV ((Pseudofunctor.CoGrothendieck.map
          (bpa.toQuotient q).left).obj x) t)
        (by ring : (i - (K : ℤ) * (j : ℤ)) + bpa.pair.dimension - r - (j : ℤ) =
          (i - (K : ℤ) * (j : ℤ)) - (j : ℤ) + bpa.pair.dimension - r)
        gamK
      rw [hstep]
      change inc[X, (i - (K : ℤ) * (j : ℤ)) - (j : ℤ)]
          ((equivariantChowEval X ((i - (K : ℤ) * (j : ℤ)) - (j : ℤ)) hX
              ⟨bp.codim, hvK1, bp.pair, bp.classifying, bp.classifies⟩).symm
            (rationalChowReindex (X := M.X)
              (by ring : (i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r - (j : ℤ) =
                ((i - (K : ℤ) * (j : ℤ)) - (j : ℤ)) + bp.pair.dimension - r)
              (chernOperationsDMStacks M hM W d hW j
                ((i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r)
                (equivariantChowEval X (i - (K : ℤ) * (j : ℤ)) hX bpa gamK)))) =
        inc[X, i - ((K + 1 : ℕ) : ℤ) * (j : ℤ)]
          ((equivariantChowEval X (i - ((K + 1 : ℕ) : ℤ) * (j : ℤ)) hX
              ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩).symm
            (rationalChowReindex (X := M.X)
              (by ring : i + bp.pair.dimension - r - ((K + 1 : ℕ) : ℤ) * (j : ℤ) =
                (i - ((K + 1 : ℕ) : ℤ) * (j : ℤ)) + bp.pair.dimension - r)
              (chernOpsIter M hM W d hW j (K + 1) (i + bp.pair.dimension - r) gam)))
      have hgam : equivariantChowEval X (i - (K : ℤ) * (j : ℤ)) hX bpa gamK =
          rationalChowReindex (X := M.X) hK
            (chernOpsIter M hM W d hW j K (i + bp.pair.dimension - r) gam) := by
        dsimp only [gamK]
        exact LinearEquiv.apply_symm_apply _ _
      rw [hgam]
      have hKcast : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; ring
      let j1 : ℤ := i - ((K + 1 : ℕ) : ℤ) * (j : ℤ)
      let j2 : ℤ := (i - (K : ℤ) * (j : ℤ)) - (j : ℤ)
      let b1 : EdidinGrahamStablePair (K := k) r j1 X.toStackOver.chowDimension :=
        ⟨bp.codim, hv, bp.pair, bp.classifying, bp.classifies⟩
      let b2 : EdidinGrahamStablePair (K := k) r j2 X.toStackOver.chowDimension :=
        ⟨bp.codim, hvK1, bp.pair, bp.classifying, bp.classifies⟩
      let hdeg1 : (i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r - (j : ℤ) =
          j2 + bp.pair.dimension - r := by
        dsimp only [j2]; ring
      let hfinal : i + bp.pair.dimension - r - ((K + 1 : ℕ) : ℤ) * (j : ℤ) =
          j1 + bp.pair.dimension - r := by
        dsimp only [j1]; rw [hKcast]; ring
      let h3 : (i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r - (j : ℤ) =
          j1 + bp.pair.dimension - r := by
        dsimp only [j1]; rw [hKcast]; ring
      let e : rationalChowGroup M.X (j2 + bp.pair.dimension - r) =
          rationalChowGroup M.X (j1 + bp.pair.dimension - r) :=
        congrArg (rationalChowGroup M.X)
          (by dsimp only [j1, j2]; rw [hKcast]; ring : j2 + bp.pair.dimension - r =
            j1 + bp.pair.dimension - r)
      let w2 : rationalChowGroup M.X (j2 + bp.pair.dimension - r) :=
        rationalChowReindex (X := M.X) hdeg1
          (chernOperationsDMStacks M hM W d hW j
            ((i - (K : ℤ) * (j : ℤ)) + bp.pair.dimension - r)
            (rationalChowReindex (X := M.X) hK
              (chernOpsIter M hM W d hW j K (i + bp.pair.dimension - r) gam)))
      let wfinal : rationalChowGroup M.X (j1 + bp.pair.dimension - r) :=
        rationalChowReindex (X := M.X) hfinal
          (chernOpsIter M hM W d hW j (K + 1) (i + bp.pair.dimension - r) gam)
      change inc[X, j2] ((equivariantChowEval X j2 hX b2).symm w2) =
        inc[X, j1] ((equivariantChowEval X j1 hX b1).symm wfinal)
      have hcastW : cast e w2 = wfinal := by
        dsimp only [w2, wfinal]
        rw [cast_rationalChowReindex_of_eq e hdeg1 h3]
        rw [chernOperationsDMStacks_rationalChowReindex M hM W d hW j hK]
        rw [rationalChowReindex_trans
          (congrArg (fun t : ℤ => t - (j : ℤ)) hK) h3]
        have hstepDef : chernOpsIter M hM W d hW j (K + 1)
              (i + bp.pair.dimension - r) gam =
            rationalChowReindex (X := M.X)
              (by push_cast; ring :
                i + bp.pair.dimension - r - (K : ℤ) * (j : ℤ) - (j : ℤ) =
                  i + bp.pair.dimension - r - ((K + 1 : ℕ) : ℤ) * (j : ℤ))
              (chernOperationsDMStacks M hM W d hW j
                (i + bp.pair.dimension - r - (K : ℤ) * (j : ℤ))
                (chernOpsIter M hM W d hW j K
                  (i + bp.pair.dimension - r) gam)) := rfl
        rw [hstepDef, rationalChowReindex_trans _ hfinal]
      rw [inc_eval_symm_cast_of_codim X hX
        (by dsimp only [j1, j2]; rw [hKcast]; ring : j1 = j2) b1 b2 rfl HEq.rfl
        HEq.rfl e w2]
      exact congrArg (fun z => inc[X, j1]
        ((equivariantChowEval X j1 hX b1).symm z)) hcastW

/-- If a power of the identity-test cap operator of an operational class vanishes on the
total equivariant Chow module, then the corresponding power of its character-localized cap
vanishes. -/
theorem localizedEquivariantChowCap_pow_eq_zero_of_opCap_pow_eq_zero
    (X : AffineEquivariantDMStack k r) (c : equivariantOperationalChowRing X) (N : ℕ)
    (h : (equivariantOpCap X c) ^ N = 0) :
    (localizedEquivariantChowCap X c) ^ N = 0 := by
  have hpow : ∀ (t : ℕ) (b : Localization (equivariantChowDenominators.{u} r))
      (x : equivariantChowTotalModule X),
      ((localizedEquivariantChowCap X c) ^ t) (LocalizedEquivariantChow.tmul X b x) =
        LocalizedEquivariantChow.tmul X b (((equivariantOpCap X c) ^ t) x) := by
    intro t
    induction t with
    | zero =>
        intro b x
        simp only [pow_zero]
        change LocalizedEquivariantChow.tmul X b x =
          LocalizedEquivariantChow.tmul X b (((equivariantOpCap X c) ^ 0) x)
        rw [pow_zero]
        rfl
    | succ t ih =>
        intro b x
        simp only [pow_succ', mul_apply_eq_comp]
        rw [ih b x, localizedEquivariantChowCap_tmul]
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul b x =>
      rw [hpow N b x]
      have hx : ((equivariantOpCap X c) ^ N) x = 0 := by
        rw [h]
        rfl
      rw [hx, LocalizedEquivariantChow.tmul_zero]
      rfl
  | add z1 z2 ih1 ih2 =>
      rw [map_add, map_add, ih1, ih2]

/-- Nilpotence of the localized Chern cap for a bundle `V` follows from a uniform power
vanishing of the ordinary Chern operations on the mixed stages of the standard stable
pairs. -/
theorem isNilpotent_localizedEquivariantChernCap_of_mixed_pow_eq_zero
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (d j kpow : ℕ)
    (hV : ∀ (x : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (V.pullback x).rank t = d)
    (hMixed : ∀ (v : ℤ) (c : ℕ)
      (hc : X.toStackOver.chowDimension - v < (c : ℤ)),
      let a := mkStandardStablePair (k := k) (r := r) v X.toStackOver.chowDimension c hc
      let q := stackActionQuotientForget Tgrp X.stack X.action
      let M := a.mixed q
      let hM : IsSeparatedDMFiniteType M := (X.comparisons v).mixedDM a
      let W := stackFiniteLocallyFree_pullback (a.toQuotient q).left V
      let hW : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (W.pullback x).rank t = d :=
        fun x t => hV ((Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left).obj x) t
      chernOperationTotal M hM W d hW j ^ kpow = 0) :
    IsNilpotent (localizedEquivariantChernCap X V j) := by
  classical
  let cring : equivariantOperationalChowRing X :=
    ⟨(equivariantChowChernClass X V j).val,
      equivariantOperationalChowClass_mem_ring X (j : ℤ)
        (equivariantChowChernClass X V j)⟩
  refine ⟨kpow, ?_⟩
  have hcap_eq : localizedEquivariantChernCap X V j =
      localizedEquivariantChowCap X cring :=
    localizedEquivariantChernCap_eq X V j
  rw [hcap_eq]
  apply localizedEquivariantChowCap_pow_eq_zero_of_opCap_pow_eq_zero X cring kpow
  apply DirectSum.linearMap_ext ℚ
  intro v
  apply LinearMap.ext
  intro x
  change ((equivariantOpCap X cring) ^ kpow)
      (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v x) = 0
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  · let D := X.toStackOver.chowDimension
    obtain ⟨c, hcbig⟩ := exists_nat_gt
      (max (D - v + (j : ℤ)) (D - v + (kpow : ℤ) * (j : ℤ)))
    have hc : D - v < (c : ℤ) := by
      have hle : D - v ≤ D - v + (j : ℤ) := by
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
        linarith
      exact lt_of_le_of_lt (le_trans hle (le_max_left _ _)) hcbig
    have hck : D - (v - (kpow : ℤ) * (j : ℤ)) < (c : ℤ) := by
      have hle : D - (v - (kpow : ℤ) * (j : ℤ)) =
          D - v + (kpow : ℤ) * (j : ℤ) := by ring
      rw [hle]
      exact lt_of_le_of_lt (le_max_right _ _) hcbig
    let a : EdidinGrahamStablePair (K := k) r v D :=
      mkStandardStablePair (k := k) (r := r) v D c hc
    let q := stackActionQuotientForget Tgrp X.stack X.action
    let M := a.mixed q
    let hM : IsSeparatedDMFiniteType M := (X.comparisons v).mixedDM a
    let W := stackFiniteLocallyFree_pullback (a.toQuotient q).left V
    let hW : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (W.pullback x).rank t = d :=
      fun x t => hV ((Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left).obj x) t
    have hpowM : (chernOperationTotal M hM W d hW j) ^ kpow = 0 := by
      dsimp only [M, hM, W, hW, q, a]
      exact hMixed v c hc
    let gam : rationalChowGroup M.X (v + a.pair.dimension - r) :=
      equivariantChowEval X v hX a x
    have hck' : D - (v - (kpow : ℤ) * (j : ℤ)) < (a.codim : ℤ) := by
      dsimp only [a, mkStandardStablePair]
      exact hck
    have hiter := equivariantOpCap_chernClass_iterate_gen X V d j hV v hX a kpow hck' x
    change ((equivariantOpCap X cring) ^ kpow)
        (inc[X, v] x) = 0
    rw [hiter]
    have hzero : chernOpsIter M hM W d hW j kpow (v + a.pair.dimension - r) gam = 0 := by
      have hpowapp := chernOperationTotal_pow_apply_general M hM W d j kpow hW
        (v + a.pair.dimension - r) gam
      rw [hpowM, LinearMap.zero_apply] at hpowapp
      exact lof_rationalChowGroup_injective (X := M.X)
        (v + a.pair.dimension - r - (kpow : ℤ) * (j : ℤ))
        (hpowapp.symm.trans (map_zero (DirectSum.lof ℚ ℤ
          (fun d => rationalChowGroup M.X d)
          (v + a.pair.dimension - r - (kpow : ℤ) * (j : ℤ)))).symm)
    change inc[X, v - (kpow : ℤ) * (j : ℤ)]
        ((equivariantChowEval X (v - (kpow : ℤ) * (j : ℤ)) hX
          ⟨a.codim, hck', a.pair, a.classifying, a.classifies⟩).symm
          (rationalChowReindex (X := M.X)
            (by ring : v + a.pair.dimension - r - (kpow : ℤ) * (j : ℤ) =
              (v - (kpow : ℤ) * (j : ℤ)) + a.pair.dimension - r)
            (chernOpsIter M hM W d hW j kpow (v + a.pair.dimension - r) gam))) = 0
    rw [hzero]
    have h0 : rationalChowReindex (X := M.X)
        (by ring : v + a.pair.dimension - r - (kpow : ℤ) * (j : ℤ) =
          (v - (kpow : ℤ) * (j : ℤ)) + a.pair.dimension - r)
        (0 : rationalChowGroup M.X (v + a.pair.dimension - r - (kpow : ℤ) * (j : ℤ))) = 0 :=
      map_zero _
    rw [h0]
    have h1 : (equivariantChowEval X (v - (kpow : ℤ) * (j : ℤ)) hX
        ⟨a.codim, hck', a.pair, a.classifying, a.classifies⟩).symm
        (0 : rationalChowGroup M.X ((v - (kpow : ℤ) * (j : ℤ)) + a.pair.dimension - r)) = 0 :=
      map_zero _
    rw [h1]
    exact map_zero _
  · have : Subsingleton (EquivariantChowGroup X v) :=
      equivariantChowGroup_subsingleton X v hX
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    have h0lof : (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v)
        (0 : EquivariantChowGroup X v) = 0 := map_zero _
    rw [h0lof]
    exact map_zero _

end HodgeAtoms.Stack
