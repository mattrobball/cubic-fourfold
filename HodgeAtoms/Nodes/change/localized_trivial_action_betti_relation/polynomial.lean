module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.recovery
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.evaluation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.transfer
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.degree
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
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

open TauCeti.AlgebraicGeometry

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
local notation "Xtriv" => trivialEquivariantDMStack G hG r
local notation "Rpol" => EquivariantChowCoefficients.{0} r
local notation "inclLift" => (fun p : LocalizedTrivialActionBettiIndex r G =>
  DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup Xtriv i) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

/-- A polynomial cap relation among ordinary lifts vanishes coefficientwise
in the ordinary Chow groups, graded by the original input degrees. -/
theorem trivialActionChow_polynomial_relation
    (_hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    (s : Finset (LocalizedTrivialActionBettiIndex r G))
    (c : LocalizedTrivialActionBettiIndex r G → Rpol)
    (h : (∑ i ∈ s, equivariantOpCap Xtriv
      (equivariantChowCoefficientMap Xtriv (c i)) (inclLift i)) = 0) :
    (∑ i ∈ s, DirectSum.lof ℚ ℕ
      (fun d => Rpol ⊗[ℚ] rationalChowGroup (Base(G)).X (d : ℤ))
      i.2.1 (c i ⊗ₜ[ℚ] i.2.2)) = 0 := by
  classical
  by_cases hZ : Nonempty (GeometricPoint (Base(G)).X)
  case neg =>
    let _ := stackPoints_isEmpty_of_not_nonempty_geometricPoint (Base(G)).X hZ
    apply Finset.sum_eq_zero
    intro i _
    have hz := (rationalChowGroup_subsingleton_of_isEmpty (Base(G)).X i.2.1).elim i.2.2 0
    rw [hz, TensorProduct.tmul_zero, map_zero]
  refine trivialActionChow_of_degree_retractions r G hG ?_ s c h
  intro m v
  let Z := Xtriv
  let T := TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
  let A := trivialCoherentAction (yonedaGrp.obj T) G.val
  obtain ⟨desc, hdesc⟩ := torsorQuotientCoconeDescent (𝟙 T) G G A (𝟙 _)
  let d := (Base(G)).chowDimension
  let c := max (m+1) (d - v + 1).toNat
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
  have hm : m ≤ n := by dsimp only [n, c]; omega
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
  rw [← hdim] at df
  obtain ⟨F, Fbase, Fcap⟩ := exists_chow_transport_equiv_family hQ hD hG e he
    (projProductIter_proj ℂ (List.replicate r n) (Base(G)))
    (trivialActionMixedProjection r G hdesc a) cell hf hg.1 _ df hg.2.1
    L M hL hM lines
  obtain ⟨E, Ebase, Ecap⟩ := trivialMixedStage_evaluation_family r G hG hdesc v hZ a hr
  let t := a.pair.dimension-r
  let B := fun (u : ℤ) (hu : v ≤ u) => (F (u+t)).comp (E u hu)
  obtain ⟨R, hR⟩ := trivialActionChow_degree_retraction r G hG v n t hdim hf df B
    (fun p hp => (congrArg (F _) (Ebase p hp)).trans (Fbase _ _)) (by
      intro u hu j y
      obtain ⟨z, hz, hez⟩ := Ecap u hu j y (hM j.rev)
      refine ⟨z, hz, ?_⟩
      exact (congrArg (F _) hez).trans (Fcap j.rev (u+t) (u-1+t) (by omega)
        (E u (by omega) y)))
  exact ⟨R, fun p k hk => hR p k (fun j => (hk j).trans hm)⟩

end HodgeAtoms.Stack
