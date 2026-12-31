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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.boundary_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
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

/-- The ambient gluing locus lifts flatly in relative dimension zero to the full singular locus in any smoothing ambient for the actual universal curve. -/
theorem qrrAmbientNodeLift {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (s : d₁+d₂ ≠ 0 ∨ 3 ≤ n+1) :
    let π := (actualStabilizationStableRange A (n+1) (d₁+d₂) s).2.val.2.1
    ∀ (_ : IsFlatMorphismDMStacks π.left) (_ : IsPureRelativeDimensionDMStacks π.left 1)
      (B : GWSmoothingAmbient π),
    let Z := StackOver.twoFibreProduct B.toTotal B.inc
    ∃ u : StackOver.Hom D.U Z,
      Cell(D.U.X,M(A,n+2,d₁+d₂).X;u.left.vcomp (StackOver.twoFibreProductFst B.toTotal B.inc).left,D.node.left) ∧
      IsFlatMorphismDMStacks u.left ∧ IsPureRelativeDimensionDMStacks u.left 0 := by
  intro π flat one B Z
  obtain ⟨e,el,er⟩ := qrrFlowGRRBoundaryMarks I
  obtain ⟨C⟩ := oneNodeCut_exists A d₁ d₂ (d₁+d₂) rfl (Fin.last I.card) 0 e
  obtain ⟨u,hu,⟨l⟩,⟨r⟩⟩ := qrrAmbientCut D C
  let w := show C.stack.toOver ⟶ M(A,n+2,d₁+d₂).toOver from u ≫ D.node
  have hw : Stack.IsClosedImmersion w.left := Stack.IsClosedImmersion.precomp_fiberwiseEquiv
    u.left hu D.node.left (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 D.regular).1)
  let p := show C.stack.toOver ⟶ D.W.toOver from u ≫ D.toWide
  obtain ⟨G⟩ := cutGluingTransport (Q := D.W) (Q' := C.stack) p
    (x := D.wideLeft) (y := D.wideRight) (g := D.glue)
    (x' := show C.stack.toOver ⟶ M(A,I.card+2,d₁).toOver from C.first ≫ D.sec.hom)
    (y' := C.second) (g' := w)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.wideLeft.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left D.toWide_left.some ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.left.left D.sec.hom.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) l D.sec.hom.left)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.wideRight.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left D.toWide_right.some ≪≫ r)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.glue.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left D.node_eq.some) D.gluing
  have result := qrrActualNodeClass (C.splitClass_isNodeClass rfl) s w hw
  obtain ⟨hC,v,⟨c⟩,vf,vz,_⟩ := result (by
    intro hM W f hf ν hν T z
    have pl : ∀ t : {t // t ≠ Fin.last I.card}, ∀ h,
        D.marks (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ := by
      rintro ⟨t,ht⟩
      induction t using Fin.lastCases with
      | last => exact (ht rfl).elim
      | cast t =>
        intro v
        rw [el]
        exact D.marks_left t v
    have pr : ∀ t : {t : Fin (Iᶜ.card+2) // t ≠ 0},
        D.marks (.inr t) = (e (.inr t)).succ := by
      rintro ⟨t,ht⟩
      induction t using Fin.cases with
      | zero => exact (ht rfl).elim
      | succ t => rw [er]; exact D.marks_right t ht
    exact qrrChosenPoint A (i := Fin.last I.card) (e := e) (p := D.marks)
      D.marks_extra pl pr D.stableLeft s W f hf D.sec C.glue G hν T z) flat one B
  obtain ⟨i,hi,⟨a⟩,⟨b⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv u hu
  let m := show D.U.toOver ⟶ Z.toOver from i ≫ v
  let q := (StackOver.twoFibreProductFst B.toTotal B.inc).left
  refine ⟨m,⟨Bicategory.associator (B := SchPseudofunctor.{0}) i.left v.left q ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i.left c ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) i.left u.left D.node.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a D.node.left ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) D.node.left⟩,?_⟩
  let k := (Bicategory.associator (B := SchPseudofunctor.{0}) u.left i.left v.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b v.left ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v.left ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.left).symm
  have hZ := twoFibreProduct_dmFiniteType B.nodesDM B.totalDM
    (stableMapDMRealization_dm A (n+2) (d₁+d₂)) B.inc B.toTotal
  exact (flat_pure_of_equiv (M₁ := D.U) (N₁ := Z) m v u.left hu (𝟙 Z.toOver)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X) k.hom.as (fun U => by
      simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
        (Pseudofunctor.StrongTrans.isoApp k U).isIso_hom) hC hZ).2.2 0 vf vz

end HodgeAtoms
