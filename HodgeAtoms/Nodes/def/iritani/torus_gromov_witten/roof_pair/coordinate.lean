module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A comparison of total categories compatible with their test schemes
determines the base coordinate of a morphism of slice extensions. -/
theorem sliceToBase_of_totalComparison {S B : Scheme.{0}} (b : B ⟶ S)
    (A : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (α : sliceExtension A ⟶ sliceExtension D) :
    let X := sliceExtensionTotalComparison A
    let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
    ∀ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) →
      α ≫ sliceToBase D = sliceToBase A ≫ schemeStackMap b := by
  intro X Z r hr
  refine strongTrans_eq_of_pt (P := yoneda.obj S) ?_
  intro V x
  let w : (sliceExtension A).CoGrothendieck := ⟨V,x⟩
  let z := (α.app ⟨op V⟩).toFunctor.obj x
  change SliceExtension.g (F := D) z = SliceExtension.g (F := A) x ≫ b
  have h : (r.hom.app w).left ≫ eqToHom (show x.val.base.left = V from x.property) =
      eqToHom (show z.val.base.left = V from z.property) := hr w
  apply (cancel_epi (eqToHom (show z.val.base.left = V from z.property))).mp
  rw [eqToHom_comp_sliceExtension_g, ← h, Category.assoc, ← Category.assoc _ _ b,
    eqToHom_comp_sliceExtension_g]
  exact (Over.w (r.hom.app w)).symm

end HodgeAtoms.Stack
