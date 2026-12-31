module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.connected_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_class
import HodgeAtoms.Nodes.«def».qrr_flow.grr.factor_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.factor_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.factor_gluing
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.split_images
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.expand_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory

variable {Y A : SmoothProjectiveComplexVariety} {β : H₂(Y)} {δ : H₂(A)}
  {n : ℕ} {j : Y.over ⟶ A.over}

local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
local notation "val(" A "," P ")" =>
  (Pseudofunctor.CoGrothendieck.fiber P).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap A) (Pseudofunctor.CoGrothendieck.base P).hom
local notation "deg(" A "," n "," b "," P ")" =>
  (degreeStableMapProperty A n b).prop ⟨op (Pseudofunctor.CoGrothendieck.base P)⟩
    (Pseudofunctor.CoGrothendieck.fiber P)

local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor
local notation "family(" Y "," n "," b "," T "," w ")" =>
  (stableMapFamily Y n b).obj ⟨T,w⟩

local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val

/-- The universal curve given by first-mark stabilization is Cartesian under postcomposition with a closed immersion of targets. -/
theorem qrrPostcompCartesian [AlgebraicGeometry.IsClosedImmersion j.left]
    (hy : β ≠ 0 ∨ 3 ≤ n) (ha : δ ≠ 0 ∨ 3 ≤ n)
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)}
    {q : StackOver.Hom M(Y,n+1,β) M(A,n+1,δ)}
    (hp : QrrFlowGRRPostcomp j p) (hq : QrrFlowGRRPostcomp j q) :
    IsTwoCartesian q.left d(Y,n,β,hy).2.1.left d(A,n,δ,ha).2.1.left p.left := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed A n δ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  refine isTwoCartesian_swap (isTwoCartesian_of_fullyFaithful_sides _ _ _ _
    (qrrForgetPostcomp hy ha hp hq)
    (fun T => (qrrPostcompFull hq T).symm) (fun T => (qrrPostcompFull hp T).symm) ?_)
  rintro T x y ⟨e⟩
  obtain ⟨g,ξ,rfl⟩ := exists_inclFibre_obj_eq (F := D(Y,n,β)) x
  obtain ⟨t,η,rfl⟩ := exists_inclFibre_obj_eq (F := D(A,n+1,δ)) y
  obtain ⟨ζ,hζ,⟨a⟩⟩ := qrrSlicePostcomp hp (Over.mk g) ξ
  obtain ⟨b⟩ := firstMarkingStabilization_sliceAppIso A n δ ha T t
  let l := eqToIso hζ.symm ≪≫ e ≪≫ b.app η
  have he : g = t := SliceExtension.g_eq_of_hom l.hom
  subst t
  let k := (inclFibre (F := D(A,n,δ)) T g).preimageIso l
  exact qrrExpandPostcomp hy ha hq (Over.mk g) ξ η ((asIso k.hom.hom.iso.hom.hom).symm ≪≫ a)

end HodgeAtoms
