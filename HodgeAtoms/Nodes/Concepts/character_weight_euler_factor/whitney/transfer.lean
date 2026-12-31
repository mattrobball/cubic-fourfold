module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_lof_gen
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i
local notation "Mix[" F ", " a "]" =>
  EdidinGrahamStablePair.mixed a (stackActionQuotientForget Tgrp (F).stack (F).action)

/-- Total rational Chow classes on one mixed quotient, read as equivariant classes: in every
degree where the pair is stable this is the inverse of evaluation at the pair, elsewhere zero. -/
def stablePairTransfer (F : AffineEquivariantDMStack k r) {v : ℤ}
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension) :
    (DirectSum ℤ fun m => rationalChowGroup (Mix[F, a]).X m) →ₗ[ℚ]
      (DirectSum ℤ fun i => EquivariantChowGroup F i) := by
  classical
  exact DirectSum.toModule ℚ ℤ _ fun m =>
    if h : F.toStackOver.chowDimension - (m - a.pair.dimension + r) < (a.codim : ℤ) then
      (inc[F, m - a.pair.dimension + r]).comp
        ((equivariantChowEval F (m - a.pair.dimension + r) hF
          ⟨a.codim, h, a.pair, a.classifying, a.classifies⟩).symm.toLinearMap.comp
          (rationalChowReindex (X := (Mix[F, a]).X)
            (by ring : m = m - a.pair.dimension + r + a.pair.dimension - r)))
    else 0

/-- In a stable degree the transfer is the inverse of evaluation. -/
theorem stablePairTransfer_lof (F : AffineEquivariantDMStack k r) {v : ℤ}
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (w : ℤ) (hw : F.toStackOver.chowDimension - w < (a.codim : ℤ))
    (m : ℤ) (hm : m = w + a.pair.dimension - r)
    (x : rationalChowGroup (Mix[F, a]).X m) :
    stablePairTransfer F hF a
        (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup (Mix[F, a]).X m) m x) =
      inc[F, w] ((equivariantChowEval F w hF
        ⟨a.codim, hw, a.pair, a.classifying, a.classifies⟩).symm
          (rationalChowReindex (X := (Mix[F, a]).X) hm x)) := by
  classical
  obtain rfl : w = m - a.pair.dimension + r := by omega
  unfold stablePairTransfer
  rw [DirectSum.toModule_lof, dite_eq_left hw]
  rfl

/-- Every homogeneous equivariant class is the transfer of its value at the pair. -/
theorem stablePairTransfer_eval (F : AffineEquivariantDMStack k r) {v : ℤ}
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (y : EquivariantChowGroup F v) :
    stablePairTransfer F hF a
        (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup (Mix[F, a]).X m)
          (v + a.pair.dimension - r) (equivariantChowEval F v hF a y)) = inc[F, v] y := by
  rw [stablePairTransfer_lof F hF a v a.stableRange _ rfl, rationalChowReindex_rfl]
  exact congrArg _ (LinearEquiv.symm_apply_apply (equivariantChowEval F v hF a) y)

/-- The transfer carries the Chern operations of the pulled-back bundle on the mixed quotient to
the caps with the equivariant Chern classes, as long as the target degree is stable. -/
theorem equivariantOpCap_stablePairTransfer (F : AffineEquivariantDMStack k r) {v : ℤ}
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (n s : ℕ)
    (hN : ∀ (x : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (N.pullback x).rank t = n)
    (hM : IsSeparatedDMFiniteType (Mix[F, a]))
    (hr : ∀ (x : (Mix[F, a]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (a.toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback x).rank t = n)
    (m : ℤ)
    (hm : F.toStackOver.chowDimension - (m - a.pair.dimension + r - s) < (a.codim : ℤ))
    (x : rationalChowGroup (Mix[F, a]).X m) :
    equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (stablePairTransfer F hF a
          (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup (Mix[F, a]).X m) m x)) =
      stablePairTransfer F hF a
        (chernOperationTotal (Mix[F, a]) hM (stackFiniteLocallyFree_pullback (a.toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left N) n hr s
          (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup (Mix[F, a]).X m) m x)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ, m = w + a.pair.dimension - r := ⟨m - a.pair.dimension + r, by ring⟩
  subst hw
  have hs : F.toStackOver.chowDimension - (w - (s : ℤ)) < (a.codim : ℤ) := by
    have h : w + (a.pair.dimension : ℤ) - r - a.pair.dimension + r - s = w - s := by ring
    rwa [h] at hm
  have hw : F.toStackOver.chowDimension - w < (a.codim : ℤ) := by omega
  have e := chernOperationTotal_lof (Mix[F, a]) hM (stackFiniteLocallyFree_pullback (a.toQuotient
    (stackActionQuotientForget Tgrp F.stack F.action)).left N) n hr s _ x
  rw [stablePairTransfer_lof F hF a w hw _ rfl, rationalChowReindex_rfl, e,
    stablePairTransfer_lof F hF a (w - (s : ℤ)) hs _ (by ring)]
  refine (equivariantOpCap_chernClass_lof_gen F N n s hN w hF
    ⟨a.codim, hw, a.pair, a.classifying, a.classifies⟩ hs hM hr (by ring) _).trans ?_
  exact congrArg (fun z => inc[F, w - (s : ℤ)] ((equivariantChowEval F (w - (s : ℤ)) hF
    ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩).symm
      (rationalChowReindex (X := (Mix[F, a]).X) _ (chernOperationsDMStacks (Mix[F, a]) hM
        (stackFiniteLocallyFree_pullback (a.toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left N) n hr s _ z))))
    (LinearEquiv.apply_symm_apply (equivariantChowEval F w hF
      ⟨a.codim, hw, a.pair, a.classifying, a.classifies⟩) x)

end HodgeAtoms.Stack
