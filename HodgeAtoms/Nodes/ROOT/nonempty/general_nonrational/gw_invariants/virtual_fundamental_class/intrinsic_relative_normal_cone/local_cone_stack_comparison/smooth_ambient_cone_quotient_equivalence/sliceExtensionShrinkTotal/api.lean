module

public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u v u' v'
variable {C : Type u} [Category.{v} C] {X : C}
  {F G : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{v', u'}}
  [∀ b, LocallySmall.{w} (F.obj b)] [∀ b, LocallySmall.{w} (G.obj b)]

/-- Total category comparison between `α` and `(sliceExtensionMap (Pseudofunctor.shrinkHomsMap.{w} α))`. -/
theorem sliceExtension_shrinkHomsMap_totalComparison (α : F ⟶ G) :
    ∃ comparison :
      (sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F) ⋙ shrinkHomsTotalComparison F) ⋙
          Pseudofunctor.CoGrothendieck.map α ≅
        Pseudofunctor.CoGrothendieck.map (sliceExtensionMap (Pseudofunctor.shrinkHomsMap.{w} α)) ⋙
          (sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} G) ⋙ shrinkHomsTotalComparison G),
      ∀ x, Functor.IsHomLift (Over.forget X) (𝟙 x.base) (comparison.hom.app x).base := by
  refine ⟨NatIso.ofComponents (fun A => Iso.refl _) (fun {A B} f => ?_), fun x => by
    change Functor.IsHomLift (Over.forget X) (𝟙 x.base) (𝟙 _)
    exact IsHomLift.id (p := Over.forget X) (a := x.fiber.1.base) x.fiber.2⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have h1 : (sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} G)).map
      ((Pseudofunctor.CoGrothendieck.map (sliceExtensionMap (Pseudofunctor.shrinkHomsMap.{w} α))).map f) =
      (Pseudofunctor.CoGrothendieck.map (Pseudofunctor.shrinkHomsMap.{w} α)).map ((sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F)).map f) := by
    have e := (sliceMapE (Pseudofunctor.shrinkHomsMap.{w} α)).hom.naturality f
    exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
  change (Pseudofunctor.CoGrothendieck.map α).map
      ((shrinkHomsTotalComparison F).map ((sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F)).map f)) =
    (shrinkHomsTotalComparison G).map
      ((sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} G)).map
        ((Pseudofunctor.CoGrothendieck.map (sliceExtensionMap (Pseudofunctor.shrinkHomsMap.{w} α))).map f))
  refine Eq.trans ?_ (congrArg (shrinkHomsTotalComparison G).map h1).symm
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  let k := (sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F)).map f
  let I := ShrinkHoms.inverse.{w} (G.obj ⟨op ((sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F)).obj A).base⟩)
  symm
  refine (I.map_comp (((Pseudofunctor.shrinkHomsMap.{w} α).app ⟨op ((sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F)).obj A).base⟩).toFunctor.map k.fiber)
    (((Pseudofunctor.shrinkHomsMap.{w} α).naturality k.base.op.toLoc).hom.toNatTrans.app
      ((sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms.{w} F)).obj B).fiber)).trans ?_
  exact congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _)
    (shrinkHoms_inverse_map_functor_map _)

end HodgeAtoms.Stack
