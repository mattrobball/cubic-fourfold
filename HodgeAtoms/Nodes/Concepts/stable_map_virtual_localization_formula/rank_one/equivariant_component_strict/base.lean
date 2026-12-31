module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor.naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Y(" X ")" => StackOver.ofSlice (X).val (X).property.1 (X).property.2
variable {S : Scheme.{0}} {G : Grp (Over S)}

open HodgeAtoms.Nodes.def.stack_layer.slice_extension in
/-- The action and projection induce the same test diagram over the base. -/
@[blueprint "HodgeAtoms.strictSmulOverTest"]
theorem strictSmulOverTest {X : FppfSliceStack S}
    (act : DmStackGroupAction (G := G.X) (Y(X)).X (Y(X)).toBase) :
    let proj := groupSchemeActionProjectionPseudofunctor G.X (Y(X))
    let total := sliceExtensionTotalComparison X.val
    let over := Pseudofunctor.CoGrothendieck.forget X.val
    (Pseudofunctor.CoGrothendieck.map act.smul ⋙ total) ⋙ over =
      (Pseudofunctor.CoGrothendieck.map proj ⋙ total) ⋙ over := by
  intro proj total over
  have hobj : ∀ z : Pseudofunctor.CoGrothendieck
        (groupSchemeActionProduct G.X (Y(X))).X.toSchPseudofunctor,
      ((Pseudofunctor.CoGrothendieck.map act.smul ⋙ total) ⋙ over).obj z =
        ((Pseudofunctor.CoGrothendieck.map proj ⋙ total) ⋙ over).obj z := by
    intro z
    have hg : SliceExtension.g ((Pseudofunctor.CoGrothendieck.map act.smul).obj z).fiber =
        SliceExtension.g ((Pseudofunctor.CoGrothendieck.map proj).obj z).fiber := by
      have e1 := congrArg (fun τ : (groupSchemeActionProduct G.X (Y(X))).X.toSchPseudofunctor ⟶
          (schemeStack S).toSchPseudofunctor =>
          (τ.app ⟨op z.base⟩).toFunctor.obj z.fiber) act.smul_over
      have e2 := congrArg (fun τ : (groupSchemeActionProduct G.X (Y(X))).X.toSchPseudofunctor ⟶
          (schemeStack S).toSchPseudofunctor =>
          (τ.app ⟨op z.base⟩).toFunctor.obj z.fiber)
        (show groupSchemeActionProjectionPseudofunctor G.X (Y(X)) ≫ (Y(X)).toBase =
          (groupSchemeActionProduct G.X (Y(X))).toBase from rfl)
      exact (congrArg (fun o => o.down.as) e1).trans (congrArg (fun o => o.down.as) e2).symm
    show ((Pseudofunctor.CoGrothendieck.map act.smul).obj z).fiber.1.base =
      ((Pseudofunctor.CoGrothendieck.map proj).obj z).fiber.1.base
    rw [SliceExtension.base_eq ((Pseudofunctor.CoGrothendieck.map act.smul).obj z).fiber,
      SliceExtension.base_eq ((Pseudofunctor.CoGrothendieck.map proj).obj z).fiber, hg]
  refine CategoryTheory.Functor.ext
    (F := (Pseudofunctor.CoGrothendieck.map act.smul ⋙ total) ⋙ over)
    (G := (Pseudofunctor.CoGrothendieck.map proj ⋙ total) ⋙ over) hobj ?_
  intro z z' f
  apply Over.OverMorphism.ext
  dsimp only [over, total, proj, Functor.comp_map]
  simp only [Pseudofunctor.CoGrothendieck.forget_map]
  simp only [Over.comp_left, over_eqToHom_left_congr]
  have h1 := sliceExtensionTotalComparison_map_base_left_map
    (S := S) (F := X.val) (z := z) (z' := z') act.smul f
  have h2 := sliceExtensionTotalComparison_map_base_left_map
    (S := S) (F := X.val) (z := z) (z' := z') proj f
  rw [h1, h2]
  simp only [Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc,
    Functor.comp_obj,
    HodgeAtoms.Stack.sliceExtensionTotalComparison]

end HodgeAtoms
