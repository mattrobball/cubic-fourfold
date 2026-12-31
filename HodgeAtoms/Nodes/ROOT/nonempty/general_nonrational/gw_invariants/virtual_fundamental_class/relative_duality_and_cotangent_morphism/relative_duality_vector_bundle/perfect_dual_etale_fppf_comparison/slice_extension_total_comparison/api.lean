module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_inv_fac
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe w w' v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {S : C}

/-- The total comparison sends the vertical morphism of a fibre morphism to its underlying
morphism. -/
@[blueprint "HodgeAtoms.Stack.sliceExtensionTotalComparison_map_vertical"]
theorem sliceExtensionTotalComparison_map_vertical
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) {b : C} {x y : (totalProj F).Fiber b}
    (φ : x ⟶ y) :
    (sliceExtensionTotalComparison F).map
      (⟨𝟙 b, φ ≫ ((sliceExtension F).mapId ⟨op b⟩).inv.toNatTrans.app y⟩ :
        (⟨b, x⟩ : Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶ ⟨b, y⟩) = φ.1 := by
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (φ.1 ≫ ·) (SliceExtension.pullIdApp_inv_fac y)).trans (Category.comp_id _)

end HodgeAtoms.Stack
