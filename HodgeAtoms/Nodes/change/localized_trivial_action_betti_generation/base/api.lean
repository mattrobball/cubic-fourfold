module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.subspace
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift_evaluation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import all HodgeAtoms.Nodes.«def».chow.trivial_mixed_stage_chow_pullback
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
local notation "Lloc" => Localization (equivariantChowDenominators.{0} r)
theorem trivialEquivariantChowLift_eval_flat
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (hZ : Nonempty (GeometricPoint (Base(F)).X))
    (a : Pair(v)) (hr : r ≤ a.pair.dimension)
    (x : rationalChowGroup (Base(F)).X v) :
    let p := trivialActionMixedProjection r F hdesc a
    equivariantChowEval Z v hZ a (trivialEquivariantChowLift r F hF hdesc v x) =
      rationalChowReindex (by omega) (rationalChowFlatPullback
        (((Z).comparisons v).mixedDM a) hF p (trivialActionMixedStageProjection r F hF hdesc a).2.1 (a.pair.dimension-r) (trivialActionMixedStageProjection r F hF hdesc a).2.2.1 v x) := by
  intro p
  rw [equivariantChowEval_apply, trivialEquivariantChowLift_evaluation]
  simp only [trivialMixedStageChowPullback, dite_eq_left hr, LinearMap.comp_apply]
  rfl

theorem EdidinGrahamStablePair.toQuotient_changeDegree
    {K : Type} [Field K] {t : ℕ} {v d : ℤ} {Q : StackOver (Spec (CommRingCat.of K))}
    (a : EdidinGrahamStablePair (K := K) t v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) (Over.mk (𝟙 (Spec (CommRingCat.of K))))))
    (u : ℤ) (hu : d - u < a.codim) :
    let b : EdidinGrahamStablePair (K := K) t u d :=
      ⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩
    b.toQuotient q = a.toQuotient q := by
  rfl

theorem trivialActionMixedProjection_changeDegree
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (a : Pair(v)) (u : ℤ)
    (hu : (Base(F)).chowDimension - u < (a.codim : ℤ)) :
    let b : Pair(u) := ⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩
    trivialActionMixedProjection r F hdesc b = trivialActionMixedProjection r F hdesc a := by
  intro b
  apply Over.OverMorphism.ext
  rw [trivialActionMixedProjection_left, trivialActionMixedProjection_left]
  have he := a.toQuotient_changeDegree (stackActionQuotientForget Tgrp F
    (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)) u hu
  exact congrArg (fun f => Over.Hom.left f ≫ (trivialActionQuotientProjection Tgrp F desc hdesc).left) he

theorem trivialMixedStage_eval_shift
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (hZ : Nonempty (GeometricPoint (Base(F)).X))
    (a : Pair(v)) (hr : r ≤ a.pair.dimension)
    (u : ℤ) (hu : (Base(F)).chowDimension - u < (a.codim : ℤ))
    (x : rationalChowGroup (Base(F)).X u) :
    let b : Pair(u) := ⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩
    let p := trivialActionMixedProjection r F hdesc a
    equivariantChowEval Z u hZ b (trivialEquivariantChowLift r F hF hdesc u x) =
      rationalChowReindex (by dsimp only [b]; omega) (rationalChowFlatPullback
        (((Z).comparisons v).mixedDM a) hF p (trivialActionMixedStageProjection r F hF hdesc a).2.1
        (a.pair.dimension-r) (trivialActionMixedStageProjection r F hF hdesc a).2.2.1 u x) := by
  intro b p
  let p' := trivialActionMixedProjection r F hdesc b
  have he : p' = p := trivialActionMixedProjection_changeDegree r F hdesc v a u hu
  have hmap := dmFlatPullbackIsoInvariance (((Z).comparisons v).mixedDM a) hF p' p
    (eqToIso (congrArg Over.Hom.left he))
    (trivialActionMixedStageProjection r F hF hdesc b).2.1
    (trivialActionMixedStageProjection r F hF hdesc a).2.1 (a.pair.dimension-r)
    (trivialActionMixedStageProjection r F hF hdesc b).2.2.1
    (trivialActionMixedStageProjection r F hF hdesc a).2.2.1 u
  refine (trivialEquivariantChowLift_eval_flat r F hF hdesc u hZ b hr x).trans ?_
  exact congrArg (rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tgrp F
    (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X)
    (show u + ((a.pair.dimension-r : ℕ) : ℤ) = u + (a.pair.dimension : ℤ) - r by omega))
    (LinearMap.congr_fun hmap x)

theorem trivialActionMixed_pullback_mem
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (hZ : Nonempty (GeometricPoint (Base(F)).X))
    (a : Pair(v)) (hr : r ≤ a.pair.dimension)
    (P : Submodule Lloc (LocalizedEquivariantChow Z))
    (hp : ∀ (k : ℕ) (x : rationalChowGroup (Base(F)).X (k : ℤ)),
      localizedHomogeneousChowClass Z k (trivialEquivariantChowLift r F hF hdesc k x) ∈ P) :
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let M := a.mixed q
    let hM := ((Z).comparisons v).mixedDM a
    let p := trivialActionMixedProjection r F hdesc a
    ∀ (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup M.X d)),
      (∀ d (x : rationalChowGroup M.X d), x ∈ S d ↔
        ∀ (u : ℤ) (hu : (Base(F)).chowDimension - u < (a.codim : ℤ))
          (h : d = u + (a.pair.dimension : ℤ) - r),
          let b : Pair(u) := ⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩
          localizedHomogeneousChowClass Z u
            ((equivariantChowEval Z u hZ b).symm (rationalChowReindex h x)) ∈ P) →
      (∀ (k : ℤ) (x : rationalChowGroup (Base(F)).X k),
        rationalChowFlatPullback hM hF p (trivialActionMixedStageProjection r F hF hdesc a).2.1 (a.pair.dimension-r) (trivialActionMixedStageProjection r F hF hdesc a).2.2.1 k x ∈
          S (k + ((a.pair.dimension-r : ℕ) : ℤ))) := by
    intro q M hM p S hS k x
    by_cases hk : k < 0
    · have := rationalChowGroup_subsingleton_of_neg (Base(F)).X k hk
      rw [Subsingleton.elim x 0, map_zero]
      exact Submodule.zero_mem _
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    apply (hS _ _).mpr
    intro u hu hdeg
    have hu' : u = (m : ℤ) := by omega
    subst u
    let b : Pair((m : ℤ)) := ⟨a.codim, hu, a.pair, a.classifying, a.classifies⟩
    let E := equivariantChowEval Z m hZ b
    have he := trivialMixedStage_eval_shift r F hF hdesc v hZ a hr m hu x
    have hmem := hp m x
    rw [← E.symm_apply_apply (trivialEquivariantChowLift r F hF hdesc m x)] at hmem
    have heq := congrArg E.symm he
    rw [heq] at hmem
    exact hmem

theorem trivialActionMixed_mem_of_generation
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (v : ℤ) (hZ : Nonempty (GeometricPoint (Base(F)).X))
    (a : Pair(v)) (hr : r ≤ a.pair.dimension)
    (P : Submodule Lloc (LocalizedEquivariantChow Z))
    (hp : ∀ (k : ℕ) (x : rationalChowGroup (Base(F)).X (k : ℤ)),
      localizedHomogeneousChowClass Z k (trivialEquivariantChowLift r F hF hdesc k x) ∈ P) :
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let M := a.mixed q
    let hM := ((Z).comparisons v).mixedDM a
    let p := trivialActionMixedProjection r F hdesc a
    (∀ S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup M.X d),
      (∀ (k : ℤ) (x : rationalChowGroup (Base(F)).X k),
        rationalChowFlatPullback hM hF p (trivialActionMixedStageProjection r F hF hdesc a).2.1 (a.pair.dimension-r) (trivialActionMixedStageProjection r F hF hdesc a).2.2.1 k x ∈
          S (k + ((a.pair.dimension-r : ℕ) : ℤ))) →
      (∀ i : Fin r,
        let L := stackFiniteLocallyFree_pullback (a.toQuotient q).left
          (stackFiniteLocallyFree_pullback q.left
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))).symm
              (Finsupp.single (ULift.up i) 1)))
        ∀ (hL : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale L))
          (d : ℤ) (x : rationalChowGroup M.X d), x ∈ S d →
          @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale L) hL d x ∈ S (d-1)) →
      ∀ d, S d = ⊤) →
    ∀ y : EquivariantChowGroup Z v, localizedHomogeneousChowClass Z v y ∈ P := by
  intro q M hM p gen y
  obtain ⟨S, hS, cap⟩ := exists_mixedStage_submodules Z v hZ a P
  have top : ∀ d, S d = ⊤ := by
    refine gen S ?_ (fun i => cap (Finsupp.single (ULift.up i) 1))
    exact trivialActionMixed_pullback_mem r F hF hdesc v hZ a hr P hp S hS
  have hx := (hS _ _).mp (Submodule.eq_top_iff'.mp (top _) (equivariantChowEval Z v hZ a y))
    v a.stableRange rfl
  dsimp only at hx
  rw [rationalChowReindex_rfl] at hx
  exact (equivariantChowEval Z v hZ a).symm_apply_apply y ▸ hx

end HodgeAtoms.Stack
