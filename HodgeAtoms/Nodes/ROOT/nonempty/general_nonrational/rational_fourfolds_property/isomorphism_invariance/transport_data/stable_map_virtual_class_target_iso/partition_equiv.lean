module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_inverse_partition
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- Pull back a clopen cone partition along an equivalence, keeping the
index type and obtaining an equivalence of each pair of pieces. -/
theorem conePartition_equiv
    {K : Type u} [Field K] {M M' : StackOver (Spec (CommRingCat.of K))}
    (hM' : IsSeparatedDMFiniteType M') (g : StackOver.Hom M' M)
    (hg : g.left.IsFiberwiseEquiv) {ι : Type v} (A : ConePresentationPartition M ι)
    (hA : ∀ i, IsSeparatedDMFiniteType ((A.piece i).toStackOver M)) :
    ∃ (A' : ConePresentationPartition M' ι)
      (hA' : ∀ i, IsSeparatedDMFiniteType ((A'.piece i).toStackOver M'))
      (_ : ∀ i, IsProperMorphismDMStacks (hA' i) hM' ((A'.piece i).inclusionOver M'))
      (r : ∀ i, StackOver.Hom ((A'.piece i).toStackOver M') ((A.piece i).toStackOver M)),
      ∀ i, (r i).left.IsFiberwiseEquiv ∧ IsFlatMorphismDMStacks (r i).left ∧
        IsPureRelativeDimensionDMStacks (r i).left 0 ∧
        Nonempty (((r i).left ≫ ((A.piece i).inclusionOver M).left :
          ((A'.piece i).toStackOver M').X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅
          ((A'.piece i).inclusionOver M').left ≫ g.left) := by
  obtain ⟨A', _, hpieces, -⟩ := forgettingInversePartition g A
  let hA' := fun i => isSeparatedDMFiniteType_closedSubstack M' hM' (A'.piece i)
  have hs (i : ι) : ∃ r : StackOver.Hom ((A'.piece i).toStackOver M')
        ((A.piece i).toStackOver M), Nonempty (TwoCartesianSquareAt
          ((A.piece i).inclusionOver M).left g.left r.left ((A'.piece i).inclusionOver M').left) := by
    rw [hpieces i]
    exact cartier_inverseImage_isTwoCartesian g (A.piece i)
  choose r hr using hs
  refine ⟨A', hA', fun i => closedSubstack_inclusionOver_isProper hM' (A'.piece i) (hA' i),
    r, fun i => ?_⟩
  obtain ⟨sq⟩ := hr i
  have he : (r i).left.IsFiberwiseEquiv := isFiberwiseEquiv_of_isTwoCartesian_bottom
    (left := ((A'.piece i).inclusionOver M').left) (right := ((A.piece i).inclusionOver M).left)
    ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩ hg
  obtain ⟨_, hf, hd⟩ := equiv_isProper_flat_pureDimensionZero (hA' i) (hA i) (r i) he
  exact ⟨he, hf, hd, ⟨sq.comm⟩⟩

end HodgeAtoms.Stack
