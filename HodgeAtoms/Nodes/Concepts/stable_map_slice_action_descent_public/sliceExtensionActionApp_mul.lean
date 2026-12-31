module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.stackActionPair
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Sites.Abelian

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r














/-- Fibrewise left-action multiplication law for the descended stack action
`sliceExtensionActionApp`. -/
theorem sliceExtensionActionApp_mul {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V)
    (g₁ g₂ : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g a)))) :
    (sliceExtensionActionApp hG hS act V).obj
        (stackActionPair T (StackOver.ofSlice F hG hS) V
          ((sliceExtensionActionApp hG hS act V).obj (stackActionPair T (StackOver.ofSlice F hG hS) V a g₂))
          g₁) =
      (sliceExtensionActionApp hG hS act V).obj (stackActionPair T (StackOver.ofSlice F hG hS) V a (g₁ * g₂)) := by
  let b : (totalProj F).Fiber V.as.unop :=
    (sliceExtensionActionApp hG hS act V).obj (stackActionPair T (StackOver.ofSlice F hG hS) V a g₂)
  have h1 := sliceExtensionActionGroupPoint_pair T hG hS V a g₂
  have h2 := sliceExtensionActionGroupPoint_pair T hG hS V b g₁
  have h3 := sliceExtensionActionGroupPoint_pair T hG hS V a (g₁ * g₂)
  change act.fiberObj b (sliceExtensionActionGroupPoint hG hS V.as.unop
      (stackActionPair T (StackOver.ofSlice F hG hS) V b g₁)) =
    act.fiberObj a (sliceExtensionActionGroupPoint hG hS V.as.unop
      (stackActionPair T (StackOver.ofSlice F hG hS) V a (g₁ * g₂)))
  rw [h2, h3, map_mul]
  change act.fiberObj (act.fiberObj a (sliceExtensionActionGroupPoint hG hS V.as.unop
      (stackActionPair T (StackOver.ofSlice F hG hS) V a g₂))) _ = _
  rw [h1]
  have hmul : ∀ (U : Over S) (g₁ g₂ : (yonedaGrp.obj T).obj (op U)),
      ((act.fiberAction_V U ▸ (act.fiberAction U).ρ (g₁ * g₂)).asHom).toFunctor =
        ((act.fiberAction_V U ▸ (act.fiberAction U).ρ g₂).asHom).toFunctor ⋙
          ((act.fiberAction_V U ▸ (act.fiberAction U).ρ g₁).asHom).toFunctor := by
    intro U g₁ g₂
    rw [map_mul]
    have aux : ∀ {C D : Cat.{u, u + 1}} (h : C = D) (f₁ f₂ : End C),
        ((h ▸ (f₁ * f₂)).asHom).toFunctor =
          ((h ▸ f₂).asHom).toFunctor ⋙ ((h ▸ f₁).asHom).toFunctor := by
      intro C D h f₁ f₂; subst h; rfl
    exact aux (act.fiberAction_V U) _ _
  apply Subtype.ext
  apply Pseudofunctor.CoGrothendieck.ext
  · rfl
  · exact heq_of_eq (congrArg (fun H => H.obj a.1.fiber) (hmul a.1.base _ _)).symm



end HodgeAtoms
