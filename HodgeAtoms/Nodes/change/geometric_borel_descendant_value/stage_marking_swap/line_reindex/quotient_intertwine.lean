module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.strongTransIsoOfCoGrothendieckMapIsoPublic
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

open Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A map of a coherent action that intertwines a cocone with an endomorphism `e` of its target
descends to the quotient, where it intertwines the descended map with `e`. -/
theorem IsTorsorQuotientCoconeEvaluation.exists_iso_of_intertwines {S : Scheme.{u}}
    {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {ρ : H ⟶ G} {X Z : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val}
    (hd : IsTorsorQuotientCoconeEvaluation ρ X Z A c d)
    (t : A.action ⟶ A.action) (e : Z.val ⟶ Z.val)
    (h : Nonempty (t ≫ c ≅ c ≫ (CategoryTheory.Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e)) :
    Nonempty (stackActionQuotientSliceMap H X X (A.restrictGroup (yonedaGrp.map ρ))
        (A.restrictGroup (yonedaGrp.map ρ))
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := A) t) ≫ d ≅
      d ≫ e) := by
  rw [IsTorsorQuotientCoconeEvaluation.iff_restrictGroup] at hd
  obtain ⟨q⟩ := restrictGroupHom_whiskerLeft_iso ρ A c t e h
  have h₁ := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap H
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := A) t) hd
  have h₂ := IsTorsorQuotientCoconeEvaluationId.postcomp H e q hd
  obtain ⟨ε, hε⟩ := h₁.existsIso H h₂
  exact ⟨strongTransIsoOfCoGrothendieckMapIsoPublic ε hε⟩

/-- An intertwining on the slice extends to the stack of all schemes. -/
theorem exists_iso_sliceExtensionMap_comp {S : Scheme.{0}}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {j : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    (hj : IsSliceInclusion.{1, 0, 0, 1} Q j) (α : Q ⟶ Q) (b : sliceExtension Q ⟶ Z) (R : Z ⟶ Z)
    (d : Q ⟶ (Over.forget S).op.toPseudofunctor.comp Z)
    (hb : Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d))
    (hα : Nonempty (α ≫ d ≅ d ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft R)) :
    Nonempty (sliceExtensionMap α ≫ b ≅ b ≫ R) := by
  obtain ⟨e⟩ := hb
  obtain ⟨h⟩ := hα
  obtain ⟨a⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hj hj α
    (sliceExtensionMap α) (sliceMap_isCoherentSliceComparison α)
  let abs := (Over.forget S).op.toPseudofunctor
  exact ⟨strongTransIsoOfSliceRestriction hj
    (whiskerLeftIso j (abs.whiskerLeftComp (sliceExtensionMap α) b) ≪≫
      (associator j (abs.whiskerLeft (sliceExtensionMap α)) (abs.whiskerLeft b)).symm ≪≫
      whiskerRightIso a (abs.whiskerLeft b) ≪≫ associator α j (abs.whiskerLeft b) ≪≫
      whiskerLeftIso α e ≪≫ h ≪≫ whiskerRightIso e.symm (abs.whiskerLeft R) ≪≫
      associator j (abs.whiskerLeft b) (abs.whiskerLeft R) ≪≫
      whiskerLeftIso j (abs.whiskerLeftComp b R).symm)⟩

end HodgeAtoms.Stack
