module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.map_eq.api
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
open Pseudofunctor (CoGrothendieck)

/-- The comparison on total categories commutes with a map of slice stacks. -/
theorem bigJFixed_slice_compare {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : F ⟶ H)
    : CoGrothendieck.map (sliceExtensionMap α) ⋙ sliceExtensionTotalComparison H =
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map α := by
  refine CategoryTheory.Functor.ext (fun x => rfl) ?_
  intro x y f
  change (sliceExtensionTotalComparison H).map ((CoGrothendieck.map (sliceExtensionMap α)).map f) =
    𝟙 _ ≫ (CoGrothendieck.map α).map ((sliceExtensionTotalComparison F).map f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rw [sliceExtensionTotalComparison_map_eq, sliceExtensionTotalComparison_map_eq]
  refine Eq.trans ?_ ((CoGrothendieck.map α).map_comp f.fiber.1 _).symm
  exact (Category.assoc ((CoGrothendieck.map α).map f.fiber.1) (sliceMapPsi α f.base y.fiber).1 _).trans
    (congrArg ((CoGrothendieck.map α).map f.fiber.1 ≫ ·) (sliceMapPsi_fac α f.base y.fiber))

end HodgeAtoms.Stack
