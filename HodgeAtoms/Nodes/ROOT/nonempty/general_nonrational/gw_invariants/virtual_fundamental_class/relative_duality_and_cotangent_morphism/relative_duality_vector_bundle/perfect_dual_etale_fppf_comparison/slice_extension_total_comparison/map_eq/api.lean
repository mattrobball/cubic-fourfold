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

/-- The slice extension total comparison on a morphism is its fibre map followed by the
canonical cartesian lift at the codomain. -/
theorem sliceExtensionTotalComparison_map_eq
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) {A B : Pseudofunctor.CoGrothendieck (sliceExtension F)}
    (f : A ⟶ B) :
    (sliceExtensionTotalComparison F).map f = f.fiber.1 ≫
      (let f' : Over.mk (f.base ≫ SliceExtension.g B.fiber) ⟶ Over.mk (SliceExtension.g B.fiber) :=
        Over.homMk f.base rfl
       let x : F.obj ⟨op (Over.mk (SliceExtension.g B.fiber))⟩ :=
        (SliceExtension.base_eq B.fiber).symm ▸ B.fiber.1.fiber
       let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f'
       (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta B.fiber))
         (Pseudofunctor.CoGrothendieck.cartesianLift x f') : d ⟶ Subtype.val B.fiber)) := by
  rfl

end HodgeAtoms.Stack
