module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_independence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
import HodgeAtoms.Nodes.«def».qrr_flow.grr.closed_vertex
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_node_class
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_closed
import HodgeAtoms.Nodes.«def».qrr_flow.grr.chosen_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_splitting
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack QRR
open scoped Classical
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- For a fixed splitting of the curve degree the cut has a flat lift to the full nodal centre that pulls the virtual node class back to the splitting class. -/
theorem qrrCutActualClass {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    {x₁ x₂ : H₂(F)} (hx : x₁ + x₂ = β) (K : QrrFlowGRRNodeCut D x₁ x₂) :
    let w := show K.cut.stack.toOver ⟶ M(F,n+2,β).toOver from
      K.toNodes ≫ StackOver.twoFibreProductFst D.post D.node
    let hM := stableMapDMRealization_dm F (n+1) β
    let hC := stableMapDMRealization_dm F (n+2) β
    let π := (actualStabilizationStableRange F (n+1) β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
      (A : GWSmoothingAmbient π),
    let Z := StackOver.twoFibreProduct A.toTotal A.inc
    let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType A.nodesDM A.totalDM hC A.inc A.toTotal
    ∃ (hQ : IsSeparatedDMFiniteType K.cut.stack) (u : StackOver.Hom K.cut.stack Z)
      (_ : Cell(K.cut.stack.X,M(F,n+2,β).X;u.left.vcomp (StackOver.twoFibreProductFst A.toTotal A.inc).left,w.left))
      (flat' : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
      (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = OneNodeCut.dim F x₁ x₂ (I.card+1) (Iᶜ.card+2)),
      K.cut.splitClass = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat' 0 zero _
        (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _
          (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass F (n+1) β d)))) := by
  intro w
  have h₁ := qrrCutClosed D K.cut K.isPostLeft K.isPostRight K.toNodes K.left_eq.some K.right_eq.some
  have h₂ := isClosedImmersion_twoFibreProductFst D.node D.post
    (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 D.regular).1)
  have hw : Stack.IsClosedImmersion w.left := closedImmersionCompositionOnStacks _ _ h₁ h₂
  refine qrrActualNodeClass (K.cut.splitClass_isNodeClass hx) stable w hw ?_
  intro hM W f hf ν hν T z
  have pl : ∀ t : {t // t ≠ Fin.last I.card}, ∀ h,
      D.marks (.inl ⟨t.val.succ,h⟩) = (K.marks (.inl t)).succ := by
    rintro ⟨t,ht⟩
    induction t using Fin.lastCases with
    | last => exact (ht rfl).elim
    | cast t =>
      intro v
      rw [K.marks_left]
      exact D.marks_left t v
  have pr : ∀ t : {t : Fin (Iᶜ.card+2) // t ≠ 0},
      D.marks (.inr t) = (K.marks (.inr t)).succ := by
    rintro ⟨t,ht⟩
    induction t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t => rw [K.marks_right]; exact D.marks_right t ht
  exact qrrChosenPoint F (i := Fin.last I.card) (e := K.marks) (p := D.marks)
    D.marks_extra pl pr K.stableLeft stable W f hf K.sec K.cut.glue K.wide hν T z

end HodgeAtoms
