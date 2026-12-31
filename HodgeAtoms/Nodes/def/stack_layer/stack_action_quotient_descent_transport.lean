module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.Defs

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.cogrothendieck_isomorphism_fiber_component
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import StacksFrontier.CategoryTheory.Sites.Stack.Transport.StackTransport
import TauCeti.CategoryTheory.FiberedCategory.Fiber

public section

open CategoryTheory
open scoped Bicategory

universe uC vC uX vX w z

namespace HodgeAtoms.Stack

/-- Transport of groupoid fibres and the stack condition along an equivalence of total
categories over the base. -/
@[blueprint "stack_action_quotient_descent_transport"]
theorem transport_isStack_of_equivalence_forget_eq {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} {𝒳 : Type uX} [Category.{vX} 𝒳]
    {q : 𝒳 ⥤ C} [q.IsFibered]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (e : F.CoGrothendieck ≌ 𝒳)
    (he : e.functor ⋙ q = Pseudofunctor.CoGrothendieck.forget F)
    (hgrp : ∀ U : C, IsGroupoid (q.Fiber U)) (hq : (Stacks.CategoryTheory.Functor.IsStack q) J) :
    (∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) ∧ F.IsStack J := by
  classical
  let p := Pseudofunctor.CoGrothendieck.forget F
  have hg : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩) := by
    intro U
    let i := Pseudofunctor.CoGrothendieck.ι F U.unop
    have hc : (i ⋙ e.functor) ⋙ q = (Functor.const _).obj U.unop := by
      rw [Functor.assoc, he]
      exact Pseudofunctor.CoGrothendieck.comp_const F U.unop
    let k := Functor.Fiber.inducedFunctor hc
    letI : IsGroupoid (q.Fiber U.unop) := hgrp U.unop
    refine ⟨fun {a b} f => ?_⟩
    haveI : IsIso (k.map f) := IsGroupoid.all_isIso _
    haveI : IsIso (e.functor.map (i.map f)) := by
      change IsIso (Functor.Fiber.fiberInclusion.map (k.map f))
      infer_instance
    haveI : IsIso (i.map f) := isIso_of_reflects_iso _ e.functor
    haveI : IsIso ((i.map f).fiber) := HodgeAtoms.coGrothendieckIsomorphismFiberComponent (i.map f)
    change IsIso (f ≫ (F.mapId ⟨U⟩).inv.toNatTrans.app b) at this
    exact IsIso.of_isIso_comp_right f ((F.mapId ⟨U⟩).inv.toNatTrans.app b)
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p) := by
    letI : ∀ U : C, IsGroupoid (F.obj ⟨Opposite.op U⟩) := fun U => hg (Opposite.op U)
    haveI : p.IsFiberedInGroupoids := inferInstance
    exact Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk'
      ((Functor.isFiberedInGroupoids_iff p).mp inferInstance).2
  have hqg : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids q) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk' hgrp
  obtain ⟨G, hG, η, ε, hη, hε⟩ :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.isEquivalence_over p q hp hqg
      e.functor he inferInstance
  let X := BasedCategory.ofFunctor p
  let Y := BasedCategory.ofFunctor q
  let A : BasedFunctor X Y := ⟨e.functor, he⟩
  let B : BasedFunctor Y X := ⟨G, hG⟩
  let E : Stacks.CategoryTheory.BasedCategory.Equivalence X Y :=
    { functor := A
      inverse := B
      unitIso := BasedNatIso.mkNatIso η hη
      counitIso := BasedNatIso.mkNatIso ε hε }
  have hs : (Stacks.CategoryTheory.Functor.IsStack p) J := E.symm.isStack J hq
  exact ⟨hg, (pseudofunctor_isStack_iff_forget F J).2 hs⟩

end HodgeAtoms.Stack
