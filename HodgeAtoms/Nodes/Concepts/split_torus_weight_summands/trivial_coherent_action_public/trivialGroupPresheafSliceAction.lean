module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.GroupPresheafSliceAction

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false




/-- The trivial strict action of a group presheaf on a category-valued pseudofunctor: every
section acts on its fiber by the identity functor, with restriction compatibility and unit and
composition coherence given by the pseudofunctor comparisons. -/
def trivialGroupPresheafSliceAction {C : Type v} [Category.{u, v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{u}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    GroupPresheafSliceAction G F where
  fiberAction U := Action.trivial (G.obj (op U)) (F.obj ⟨op U⟩)
  fiberAction_V _ := rfl
  act_pull _ _ := rfl
  act_mapId U g ξ := by
    change (F.mapId ⟨op U⟩).inv.toNatTrans.app ξ =
      (F.mapId ⟨op U⟩).inv.toNatTrans.app ξ ≫ 𝟙 _
    exact (Category.comp_id _).symm
  mapComp_coherence a b g ξ := by
    change (F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app ξ =
      𝟙 _ ≫ (F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app ξ ≫ 𝟙 _
    simp



end HodgeAtoms
