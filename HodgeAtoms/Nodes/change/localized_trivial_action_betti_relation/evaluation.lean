module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.subspace
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift_evaluation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.descent
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative

import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
variable (r : ℕ) (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (Base(F)))
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
local notation "Z" => (⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩ : AffineEquivariantDMStack ℂ r)
local notation "Pair(" u ")" => EdidinGrahamStablePair (K := ℂ) r u (Base(F)).chowDimension
local notation "inc" => DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Z i)

theorem trivialMixedStage_evaluation_family
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (hZ : Nonempty (GeometricPoint (Base(F)).X))
    (a : Pair(v)) (hr : r ≤ a.pair.dimension) :
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let Q := a.mixed q
    let hQ := ((Z).comparisons v).mixedDM a
    let p := trivialActionMixedProjection r F hdesc a
    let t := a.pair.dimension-r
    ∃ E : ∀ u : ℤ, v ≤ u → EquivariantChowGroup Z u →ₗ[ℚ] rationalChowGroup Q.X (u+t),
      (∀ (i : LocalizedTrivialActionBettiIndex r F) (hi : v ≤ (i.2.1 : ℤ)),
        E i.2.1 hi (trivialEquivariantChowLift r F hF i.1.2 i.2.1 i.2.2) =
          rationalChowFlatPullback hQ hF p (trivialActionMixedStageProjection r F hF hdesc a).2.1
            t (trivialActionMixedStageProjection r F hF hdesc a).2.2.1 i.2.1 i.2.2) ∧
      ∀ (u : ℤ) (hu : v ≤ u-1) (j : Fin r) (y : EquivariantChowGroup Z u),
        let χ := Finsupp.single ((ULift.up j.rev : ULift.{0} (Fin r))) (1 : ℤ)
        let L := stackFiniteLocallyFree_pullback (a.toQuotient q).left
          (stackFiniteLocallyFree_pullback q.left
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))).symm χ))
        ∀ (hL : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Q.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale L)),
        ∃ z : EquivariantChowGroup Z (u-1),
          equivariantOpCap Z (equivariantChowCoefficientMap Z
            (equivariantChowCharacterGenerator (r := r) χ)) (inc u y) = inc (u-1) z ∧
          E (u-1) hu z = rationalChowReindex (by omega)
            (@firstChernChowOperation ℂ _ Q hQ (stackFiniteLocallyFree_toEtale L) hL (u+t)
              (E u (by omega) y)) := by
  intro q Q hQ p t
  have stable (u : ℤ) (hu : v ≤ u) : (Base(F)).chowDimension - u < (a.codim : ℤ) := by
    have := a.stableRange
    omega
  let b := fun (u : ℤ) (hu : v ≤ u) =>
    (⟨a.codim, stable u hu, a.pair, a.classifying, a.classifies⟩ : Pair(u))
  have shift (u : ℤ) : u + (a.pair.dimension : ℤ) - r = u+t := by dsimp only [t]; omega
  let E := fun (u : ℤ) (hu : v ≤ u) =>
    (rationalChowReindex (X := Q.X) (shift u)).comp (equivariantChowEval Z u hZ (b u hu)).toLinearMap
  have eval (u : ℤ) (hu : v ≤ u) (x : EquivariantChowGroup Z u) :
      E u hu x = rationalChowReindex (X := Q.X) (shift u)
        (equivariantChowEval Z u hZ (b u hu) x) := rfl
  refine ⟨E, ?_, ?_⟩
  · intro i hi
    rw [trivialEquivariantChowLift_independent r F hF i.1.2 hdesc]
    rw [eval _ hi]
    erw [trivialMixedStage_eval_shift r F hF hdesc v hZ a hr _ (stable _ hi) i.2.2,
      rationalChowReindex_trans, rationalChowReindex_rfl]
  intro u hu j y χ L hL
  have hu' : v ≤ u := by omega
  have hs := equivariantOpCap_characterGenerator_eval Z χ u hZ (b u hu')
    (stable _ hu) y hL
  refine ⟨_, hs, ?_⟩
  have compat {m n : ℤ} (h : m = u+t) (h' : n = u-1+t)
      (h₀ : m-1 = n) (h₁ : u+t-1 = u-1+t)
      (e : EquivariantChowGroup Z (u-1) ≃ₗ[ℚ] rationalChowGroup Q.X n)
      (x : rationalChowGroup Q.X m) :
      rationalChowReindex h' (e (e.symm (rationalChowReindex h₀
        (@firstChernChowOperation ℂ _ Q hQ _ hL m x)))) =
      rationalChowReindex h₁ (@firstChernChowOperation ℂ _ Q hQ _ hL (u+t)
        (rationalChowReindex h x)) := by
    rw [LinearEquiv.apply_symm_apply, rationalChowReindex_trans,
      @firstChernChowOperation_reindex ℂ _ Q hQ _ hL _ _ h (by omega),
      rationalChowReindex_trans]
  exact compat (shift u) (shift (u-1)) (by omega) (by omega)
    (equivariantChowEval Z (u-1) hZ (b (u-1) hu))
    (equivariantChowEval Z u hZ (b u hu') y)

end HodgeAtoms.Stack
