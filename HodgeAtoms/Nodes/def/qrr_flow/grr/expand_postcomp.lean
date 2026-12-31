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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.expand_point
import HodgeAtoms.Nodes.«def».qrr_flow.grr.stable_point_iso
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_fibre_iso
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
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

/-- First-mark stabilization commutes with postcomposition by a closed immersion of targets. -/
theorem qrrForgetPostcomp [AlgebraicGeometry.IsClosedImmersion j.left]
    (hy : β ≠ 0 ∨ 3 ≤ n) (ha : δ ≠ 0 ∨ 3 ≤ n)
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)}
    {q : StackOver.Hom M(Y,n+1,β) M(A,n+1,δ)}
    (hp : QrrFlowGRRPostcomp j p) (hq : QrrFlowGRRPostcomp j q) :
    Nonempty ((show M(Y,n+1,β).X.toSchPseudofunctor ⟶ M(A,n,δ).X.toSchPseudofunctor from
      d(Y,n,β,hy).2.1.left ≫ p.left) ≅ q.left ≫ d(A,n,δ,ha).2.1.left) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed A n δ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  refine qrrStableSliceIso (Y := Y) (β := β) (n := n+1) (Z := M(A,n,δ))
    (stableMapDMRealization_dm A n δ) _ _ ?_
  intro T η x
  obtain ⟨ζ,hζ,⟨e⟩⟩ := qrrSlicePostcomp hq T η
  let y := (d(Y,n,β,hy).1.app ⟨op T⟩).toFunctor.obj η
  obtain ⟨ξ,hξ,⟨a⟩⟩ := qrrSlicePostcomp hp T y
  let u := qrrPostcompTarget Y A j T
  have : AlgebraicGeometry.IsClosedImmersion u := qrrPostcompTarget_isClosedImmersion Y A j T
  obtain ⟨c⟩ := mixedForgetVertical_fibreIso Y A n β δ hy ha T η ζ u
    (qrrPostcompTarget_snd Y A j T) (asIso e.hom.curve.hom)
    e.hom.curve.hom_comp_toBase e.hom.curve.marking_comp_hom e.hom.hom_comp_map ξ a
  obtain ⟨l⟩ := firstMarkingStabilization_sliceAppIso Y n β hy T.left T.hom
  exact ⟨app(p,T.left).mapIso (l.app η) ≪≫ eqToIso hξ ≪≫ c.symm ≪≫
    app(d(A,n,δ,ha).2.1,T.left).mapIso (eqToIso hζ.symm)⟩

/-- If the stabilization of a family comes from the closed target, the original family comes from that target in the same degree. -/
theorem qrrExpandPostcomp [AlgebraicGeometry.IsClosedImmersion j.left]
    (hy : β ≠ 0 ∨ 3 ≤ n) (ha : δ ≠ 0 ∨ 3 ≤ n)
    {q : StackOver.Hom M(Y,n+1,β) M(A,n+1,δ)}
    (hq : QrrFlowGRRPostcomp j q) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    letI := degreeStableMapProperty_isClosed A n δ
    letI := degreeStableMapProperty_isClosed A (n+1) δ
    ∀ (T : Over B₀) (x : D(Y,n,β).obj ⟨op T⟩) (y : D(A,n+1,δ).obj ⟨op T⟩),
      let z := (d(A,n,δ,ha).1.app ⟨op T⟩).toFunctor.obj y
      (z.obj.of.obj ≅ x.obj.of.obj.postcomp (qrrPostcompTarget Y A j T)
        (qrrPostcompTarget_snd Y A j T)) →
      app(q,T.left).essImage (SliceExtension.mk (F := D(A,n+1,δ)) T.hom y) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed A n δ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  intro T x y z k
  let r := d(A,n,δ,ha).2.2.2 T y
  let t := y.obj.of.obj.curve.marking 0 ≫ r ≫ k.hom.curve.hom
  obtain ⟨b,_⟩ := (actualStabilizationStableRange_curve_and_fibers A n δ ha).2.2.2 T y
  have ht : t ≫ x.obj.of.obj.curve.toBase = 𝟙 T.left := by
    have kb : k.hom.curve.hom ≫ x.obj.of.obj.curve.toBase = z.obj.of.obj.curve.toBase :=
      k.hom.curve.hom_comp_toBase
    unfold t
    rw [Category.assoc,Category.assoc,kb]
    exact (congrArg (y.obj.of.obj.curve.marking 0 ≫ ·) b).trans (y.obj.of.obj.curve.marking_comp_toBase 0)
  obtain ⟨η,e,he⟩ := qrrExpandPoint Y n β hy T x t ht
  obtain ⟨ζ,hζ,⟨a⟩⟩ := qrrSlicePostcomp hq T η
  let u := qrrPostcompTarget Y A j T
  have : AlgebraicGeometry.IsClosedImmersion u := qrrPostcompTarget_isClosedImmersion Y A j T
  obtain ⟨m,hm,_⟩ := mixedForgetVertical_sliceIso Y A n β δ hy ha T η ζ u
    (qrrPostcompTarget_snd Y A j T) (asIso a.hom.curve.hom)
    a.hom.curve.hom_comp_toBase a.hom.curve.marking_comp_hom a.hom.hom_comp_map
  let P := PrestableMap.postcompFunctor (n := n) u (qrrPostcompTarget_snd Y A j T)
  let l := m ≪≫ P.mapIso (asIso e.hom.hom.iso.hom.hom) ≪≫ k.symm
  let v : (d(A,n,δ,ha).1.app ⟨op T⟩).toFunctor.obj ζ ≅ z :=
    ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _ l))
  refine ⟨SliceExtension.mk (F := D(Y,n+1,β)) T.hom η, ?_⟩
  suffices c : Nonempty (ζ ≅ y) from
    ⟨eqToIso hζ ≪≫ (inclFibre (F := D(A,n+1,δ)) T.left T.hom).mapIso c.some⟩
  apply qrrPointReflect A n δ ha T ζ y v
  apply (cancel_mono k.hom.curve.hom).mp
  have eq : v.hom.hom.iso.hom.hom.curve.hom ≫ k.hom.curve.hom =
      m.hom.curve.hom ≫ e.hom.hom.iso.hom.hom.curve.hom := by
    have c : l.hom ≫ k.hom = m.hom ≫ (P.mapIso (asIso e.hom.hom.iso.hom.hom)).hom := by simp [l]
    exact congrArg (fun f => f.curve.hom) c
  have am : ζ.obj.of.obj.curve.marking 0 ≫ (asIso a.hom.curve.hom).hom =
      η.obj.of.obj.curve.marking 0 := a.hom.curve.marking_comp_hom 0
  rw [Category.assoc,Category.assoc,eq,← Category.assoc _ m.hom.curve.hom,hm,
    ← Category.assoc,← Category.assoc,am,Category.assoc,he,Category.assoc]

end HodgeAtoms
