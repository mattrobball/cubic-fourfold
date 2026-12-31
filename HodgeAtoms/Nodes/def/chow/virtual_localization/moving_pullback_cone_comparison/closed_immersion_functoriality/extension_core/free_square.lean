module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chosen_frame
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_neighborhood
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_sieve
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.two_term_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import Mathlib.Algebra.Field.Equiv
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_ambientRestriction {K : Type} [Field K]
    {X S : StackOver (Spec (.of K))} {p : StackOver.Hom X S}
    (C : RelativeConeEmbeddingChart p.left) (x : C.U)
    (s : C.P ⟶ Spec (.of K)) [Smooth s] (U : C.U.Opens) (hx : x ∈ U) :
    ∃ Good : ∀ P : Scheme.{0}, (P ⟶ C.P) → Prop,
      (∀ (P : Scheme.{0}) (r : P ⟶ C.P) [Etale r] (z : P), r z = C.i x →
        ∃ (H : Scheme.{0}) (a : H ⟶ P), IsAffine H ∧ Etale a ∧ z ∈ Set.range a ∧ Good H (a ≫ r)) ∧
      ∀ (H : Scheme.{0}) (r : H ⟶ C.P), Good H r → Etale r ∧ AlgebraicGeometry.IsIntegral H ∧
        ∀ y, C.i y ∈ Set.range r → y ∈ U := by
  let := C.isClosedImmersion
  obtain ⟨V,hV,he⟩ := C.i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  refine ⟨fun H r => Etale r ∧ AlgebraicGeometry.IsIntegral H ∧ Set.range r ⊆ V, ?_, ?_⟩
  · intro P r hr z hz
    have hmem : r z ∈ V := by rw [hz]; change x ∈ C.i ⁻¹' V; rw [he]; exact hx
    let O : P.Opens := ⟨r ⁻¹' V, hV.preimage r.continuous⟩
    obtain ⟨H,hH,hI,f,_,hf,_,_,⟨u,hu⟩⟩ := regularSpecialization_smoothNeighborhood (r ≫ s)
      O.ι O.ι z ⟨⟨z,hmem⟩,rfl⟩ ⟨⟨z,hmem⟩,rfl⟩
    refine ⟨H,f ≫ O.ι,hH,inferInstance,⟨u,hu⟩,inferInstance,hI,?_⟩
    rintro _ ⟨w,rfl⟩
    exact (f w).property
  · rintro H r ⟨hr,hI,hV⟩
    refine ⟨hr,hI,fun y hy => ?_⟩
    change y ∈ (U : Set C.U)
    rw [← he]
    exact hV hy

variable {K : Type} [Field K] {X S : StackOver (Spec (.of K))} {p : StackOver.Hom X S}
set_option backward.isDefEq.respectTransparency false
theorem coneSpecialization_refinedDimension
    {C W : RelativeConeEmbeddingChart p.left}
    (sq : RelativeChartSquare (p := p.left) (p' := p.left) (g := 𝟙 X.X.toSchPseudofunctor)
      (i := 𝟙 S.X.toSchPseudofunctor) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p.left) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p.left).symm) C W)
    [Etale sq.r] (x : W.U) (s : C.P ⟶ Spec (.of K))
    (hs : C.toTarget.vcomp S.toBase = schemeStackMap s) (n : ℕ) (hd : SmoothOfRelativeDimension n s) :
    StackPoints.ofScheme W.toSource x = StackPoints.ofScheme C.toSource (sq.h x) ∧
    W.toTarget.vcomp S.toBase = schemeStackMap (sq.r ≫ s) ∧
    SmoothOfRelativeDimension n (sq.r ≫ s) := by
  have h₁ := ofScheme_eq_of_iso (X := X.X) (a := W.toSource)
    (b := (schemeStackMap sq.h).vcomp C.toSource)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) W.toSource).symm ≪≫ sq.c₁) x
  rw [ofScheme_schemeStackMap_comp] at h₁
  refine ⟨h₁,?_,?_⟩
  · rw [schemeStackMap_comp_eq, ← hs, vcomp_assoc_schemeStack]
    exact hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) W.toTarget).symm ≪≫ sq.c₂) S.toBase)
  · have h0 := (Etale.iff_smoothOfRelativeDimension_zero sq.r).mp (by infer_instance)
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) (sq.r ≫ s))

end HodgeAtoms.Stack
