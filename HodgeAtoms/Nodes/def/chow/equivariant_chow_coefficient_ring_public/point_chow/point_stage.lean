module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.scheme_model
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.mixed_equiv
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- At a standard approximation of the point the comparison identifies the
fundamental classes and intertwines the coordinate character actions. -/
theorem equivariantChowPoint_projective_stage (n : ℕ)
    (hn : (equivariantChowPoint (k := k) r).toStackOver.chowDimension < (n : ℤ) + 1) :
    let P := equivariantChowPoint (k := k) r
    let C := Stacks.Chow.fieldChowSituation k
    let q := stackActionQuotientForget Tgrp P.stack P.action
    let f := stackActionQuotientMap Tgrp P.stack P.stack P.action P.action (𝟙 _)
    ∃ a : EdidinGrahamStablePair (K := k) r 0 P.toStackOver.chowDimension,
      a.codim = n + 1 ∧ a.pair.dimension = r * (n + 1) ∧
      ∃ E : ∀ d : ℤ, (ℚ ⊗[ℤ] Stacks.Chow.chowGroup C (sX_r k n r) d) ≃ₗ[ℚ]
          rationalChowGroup (a.mixed q).X d,
        E _ ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C (sX_r k n r) ((r*n : ℕ) : ℤ)) =
          closedSubstackFundamentalChowClass (a.mixed q) ((P.comparisons 0).mixedDM a)
            (ClosedSubstack.top _) ((r*n : ℕ) : ℤ) ∧
        ∀ (j : Fin r) (d : ℤ) (x : Stacks.Chow.chowGroup C (sX_r k n r) (d + 1)),
          let L := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
            (Finsupp.single ⟨j⟩ 1)
          rationalChowReindex (by omega : d + 1 - 1 = d)
            ((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (a.mixed q) ((P.comparisons 0).mixedDM a)
              (stackFiniteLocallyFree_pullback ((a.toQuotient q).left.vcomp f.left)
                (stackFiniteLocallyFree_pullback q.left L))
              1 (d + 1) (E (d + 1) ((1 : ℚ) ⊗ₜ[ℤ] x))) =
          E d ((1 : ℚ) ⊗ₜ[ℤ] (Stacks.Chow.invCap C (sX_r k n r) (productProjLine k n r j)).capOnChow
            C (sX_r k n r) d x) := by
  intro P C q f
  obtain ⟨b, c, hc, e, _, hdim, _, _, _, hl⟩ :=
    edidinGrahamStandardPair_geometry (K := k) r (n+1) (Nat.succ_pos _)
  let a : EdidinGrahamStablePair (K := k) r 0 P.toStackOver.chowDimension :=
    ⟨n+1, by unfold P; omega, b, c, hc⟩
  have hq := stackActionQuotientForget_point_isFiberwiseEquiv Tgrp P.stack P.action
    (equivariantChowPoint_action (k := k) r)
  let g := StackOver.twoFibreProductSnd q c
  have hg : g.left.IsFiberwiseEquiv := by
    have he := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hq
    apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
    intro U
    have := he U
    exact Limits.CategoricalPullback.isEquivalence_π₂ _ _
  have hX := (P.comparisons 0).mixedDM a
  have hY := isSeparatedDMFiniteType_of_isFiberwiseEquiv g hg hX
  obtain ⟨τ⟩ := stackActionQuotientMap_forget_iso Tgrp P.stack P.stack P.action P.action (𝟙 _)
  obtain ⟨E, ht, hs⟩ := mixed_chowEquiv_line_action q c hq f.left τ hY hX
  obtain ⟨G, hG, hcap⟩ := productProj_schemeStack_comparison b.quotient n r e hY
  refine ⟨a, rfl, hdim, fun d => (G d).trans (E d), ?_, ?_⟩
  · exact (congrArg (E _) hG).trans (ht _)
  intro j d x L
  let B := stackFiniteLocallyFree_pullback c.left L
  have hL := torusCharacterLine_rank (k := k) (r := r) (Finsupp.single ⟨j⟩ 1)
  have hB := stackFiniteLocallyFree_pullback_rank c.left L 1 hL
  have hi := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 B 1 hB)
  have line : Nonempty ((B.pullback ⟨b.quotient.left, ⟨⟨𝟙 _⟩⟩⟩).obj ≅
      (Scheme.Modules.pullback e.hom.left).obj (productProjLine k n r j)) := by
    obtain ⟨l⟩ := hl ⟨j⟩
    rw [productProjLine_eq, productProjPi_eq]
    exact ⟨l ≪≫ (Scheme.Modules.pullbackComp e.hom.left
      (Limits.Pi.π (fun _ : ULift.{u} (Fin r) => P_std k n) (ULift.up j)).left).symm.app
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n+1))) k) 1)⟩
  have re {i m : ℤ} (h : i = m) (y : rationalChowGroup _ i) :
      rationalChowReindex h (E i y) = E m (rationalChowReindex h y) := by
    subst m
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  have h : d + 1 - 1 = d := by omega
  exact (congrArg (rationalChowReindex h) (@hs L hL hi (d+1) (G _ ((1 : ℚ) ⊗ₜ[ℤ] x)))).trans
    ((re h _).trans (congrArg (E d) (@hcap j B hB hi line d x)))

end HodgeAtoms.Stack
