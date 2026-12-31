module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.stable_point_iso
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_of_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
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


local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val
local notation "inc(" F "," n "," β ")" => Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty F n β).ι
local notation "red(" F "," n "," β "," s ")" =>
  Pseudofunctor.CoGrothendieck.map d(F,n,β,s).1 ⋙ inc(F,n,β)
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
local notation "Fam(" Y "," n ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)

/-- A coherently compared stack morphism is isomorphic to one inducing the strict comparison of total families. -/
theorem qrrSliceInduced {S : Scheme.{0}} 
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hf : F.IsStack (Scheme.fppfTopology.over S)) (hg : G.IsStack (Scheme.fppfTopology.over S))
    (q : F ⟶ G) (i : G ⟶ H)
    (u : StackOver.Hom (StackOver.ofSlice F hF hf) (StackOver.ofSlice G hG hg))
    (h₁ : (StackOver.ofSlice F hF hf).X.toSchPseudofunctor = sliceExtension F)
    (h₂ : (StackOver.ofSlice G hG hg).X.toSchPseudofunctor = sliceExtension G)
    (hc : IsCoherentSliceComparison h₁ h₂ q u.left) :
    ∃ p : StackOver.Hom (StackOver.ofSlice F hF hf) (StackOver.ofSlice G hG hg),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofSlice F hF hf).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice G hG hg).X.toSchPseudofunctor)) u.left p.left) ∧
      ∀ {Q : StackOver S} (x : StackOver.Hom Q (StackOver.ofSlice F hF hf)),
        Pseudofunctor.CoGrothendieck.map (show Q.toOver ⟶ (StackOver.ofSlice G hG hg).toOver from x ≫ p).left ⋙
          (sliceExtensionTotalComparison G ⋙ Pseudofunctor.CoGrothendieck.map i) =
          (Pseudofunctor.CoGrothendieck.map x.left ⋙ sliceExtensionTotalComparison F) ⋙
            (Pseudofunctor.CoGrothendieck.map q ⋙ Pseudofunctor.CoGrothendieck.map i) := by
  refine ⟨StackOver.ofSliceMap hF hG hf hg q,?_,fun x => qrrSliceComparison hF hG hf hg x q i⟩
  obtain ⟨α,ha⟩ := StackOver.ofSliceMap_comparison hF hG hf hg q
  exact iso_of_isCoherentSliceComparison h₁ h₂ (Iso.refl q) hc
    (coherentSliceComparison_of_total q (StackOver.ofSliceMap hF hG hf hg q).left α ha)

/-- A coherent comparison with a transformation on degree slices supplies a strictly compatible representative on stable maps. -/
theorem qrrForgetComparison (Y : SmoothProjectiveComplexVariety) (m n : ℕ) (β : H₂(Y))
    (u : StackOver.Hom M(Y,m,β) M(Y,n,β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y m β
    ∀ q : D(Y,m,β) ⟶ D(Y,n,β),
    IsCoherentSliceComparison (degreeForgetfulMorphism_realization Y m β)
      (degreeForgetfulMorphism_realization Y n β) q u.left →
    ∃ p : StackOver.Hom M(Y,m,β) M(Y,n,β),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(Y,m,β).X.toSchPseudofunctor) (G := M(Y,n,β).X.toSchPseudofunctor)) u.left p.left) ∧
      ∀ {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,m,β)),
        fam((show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ p),Y,n,β) =
          (Pseudofunctor.CoGrothendieck.map x.left ⋙ sliceExtensionTotalComparison D(Y,m,β)) ⋙
            (Pseudofunctor.CoGrothendieck.map q ⋙ inc(Y,n,β)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y m β
  intro q hc
  exact qrrSliceInduced (F := D(Y,m,β)) (G := D(Y,n,β))
    (H := markedMapSlicePseudofunctor Y.structureMap n)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    q (degreeStableMapProperty Y n β).ι u (degreeForgetfulMorphism_realization Y m β)
    (degreeForgetfulMorphism_realization Y n β) hc

/-- The stable-range stabilization is isomorphic to a stack map acting strictly on pulled-back marked families. -/
theorem qrrForgetSliceMap (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let u := d(Y,n,β,h)
    ∃ p : StackOver.Hom M(Y,n+1,β) M(Y,n,β),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(Y,n+1,β).X.toSchPseudofunctor) (G := M(Y,n,β).X.toSchPseudofunctor)) u.2.1.left p.left) ∧
      ∀ {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n+1,β)),
        fam((show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ p),Y,n,β) =
          (Pseudofunctor.CoGrothendieck.map x.left ⋙ sliceExtensionTotalComparison D(Y,n+1,β)) ⋙ red(Y,n,β,h) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro u
  exact qrrForgetComparison Y (n+1) n β u.2.1 u.1
    (actualStabilizationStableRange_curve_and_fibers Y n β h).1

end HodgeAtoms
