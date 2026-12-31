module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift

import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.lines
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.generation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.homogeneous_span
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.transport
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))

local notation "Lloc" => Localization (equivariantChowDenominators.{0} r)

local notation "genFun" => (fun p : LocalizedTrivialActionBettiIndex r G =>
  localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

/-- The normalized lifts span the character-localized equivariant Chow of a
proper stack. -/
@[blueprint "localized_trivial_action_betti_generation"]
theorem localizedTrivialActionBettiGeneration
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G))) :
    Submodule.span Lloc (Set.range genFun) = ⊤ := by
  classical
  let Z := trivialEquivariantDMStack G hG r
  let P := Submodule.span Lloc (Set.range genFun)
  refine localizedHomogeneousChowClass_span Z P ?_
  intro v y
  by_cases hZ : Nonempty (GeometricPoint (Base(G)).X)
  case neg =>
    have hzero := (equivariantChowGroup_subsingleton Z v hZ).elim y 0
    rw [hzero, localizedHomogeneousChowClass_eq, map_zero]
    exact (LocalizedEquivariantChow.tmul_zero Z 1).symm ▸ P.zero_mem
  let T := TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
  let A := trivialCoherentAction (yonedaGrp.obj T) G.val
  obtain ⟨desc, hdesc⟩ := torsorQuotientCoconeDescent (𝟙 T) G G A (𝟙 _)
  let d := (Base(G)).chowDimension
  let c := (d - v + 1).toNat
  have hc : d - v < (c : ℤ) := by dsimp only [c]; omega
  let n := max c 1 - 1
  let a := mkStandardStablePair (k := ℂ) (r := r) v d c hc
  obtain ⟨hd, e, he, cell, lines⟩ := trivialActionMixed_tower_lines r G hG hdesc v d c hc
  change a.pair.dimension = r * max c 1 at hd
  have hr : r ≤ a.pair.dimension := by
    rw [hd]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hdim : a.pair.dimension - r = r * n := by
    rw [hd, show n = max c 1 - 1 from rfl, Nat.mul_sub, Nat.mul_one]
  have hmem (p : LocalizedTrivialActionBettiIndex r G) : genFun p ∈ P :=
    Submodule.subset_span ⟨p, rfl⟩
  refine trivialActionMixed_mem_of_generation r G hG hdesc v hZ a hr P
    (fun k x => hmem (⟨desc, hdesc⟩, ⟨k, x⟩)) ?_ y
  intro W hpull hcap
  let q := stackActionQuotientForget T G A
  let Q := a.mixed q
  let D := projProductIter ℂ (List.replicate r n) (Base(G))
  let hQ : IsSeparatedDMFiniteType Q := (Z.comparisons v).mixedDM a
  let hD := projProductIter_dm ℂ (List.replicate r n) (Base(G)) hG
  let L := fun i : Fin r => stackFiniteLocallyFree_pullback
    (projProductIter_coordinate ℂ n r (Base(G)) i).left (stackProjSpaceO1 ℂ n)
  let M := fun i : Fin r => stackFiniteLocallyFree_pullback (a.toQuotient q).left
    (stackFiniteLocallyFree_pullback q.left (torusCharacterLine
      (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))).symm (Finsupp.single (ULift.up i) 1)))
  have hL (i : Fin r) : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf D.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale (L i)) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hD.1 _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1 (stackProjSpaceO1_rank n)))
  have hM (i : Fin r) : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Q.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale (M i)) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hQ.1 _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1
        (stackFiniteLocallyFree_pullback_rank _ _ 1 (torusCharacterLine_rank _))))
  obtain ⟨hf, df⟩ := projProductIter_proj_flat_pure ℂ n (Base(G)) hG r
  have hg := (trivialActionMixedStageProjection r G hG hdesc a).2
  have gen := projProductIter_eq_top_of_chern n (Base(G)) hG r hD hf
  rw [← hdim] at df gen
  refine rationalChow_eq_top_of_equiv_family hQ hD hG e he
    (projProductIter_proj ℂ (List.replicate r n) (Base(G)))
    (trivialActionMixedProjection r G hdesc a) cell hf hg.1 _ df hg.2.1
    L M hL hM lines ?_ W hpull (fun i => hcap i (hM i))
  exact fun U base caps => gen df U base (fun i _ => caps i)

end HodgeAtoms.Stack
