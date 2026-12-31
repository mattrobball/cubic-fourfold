module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import Mathlib.CategoryTheory.Category.Quiv

@[expose] public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

/-- Restricting the trivial action along a homomorphism of group presheaves gives the
trivial action of the source group presheaf. -/
@[blueprint "trivial_coherent_action_restrict_group"]
theorem trivialCoherentAction_restrictGroup {C : Type u} [Category.{v} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) :
    (trivialCoherentAction G F).restrictGroup ρ = trivialCoherentAction H F := by
  let g := Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  let q := Grothendieck.forget (deloopedPresheaf G)
  suffices e : g.toPseudofunctor.comp (q.toPseudofunctor.comp F) =
      (g ⋙ q).toPseudofunctor.comp F by
    change CoherentGroupPresheafAction.mk _ _ = CoherentGroupPresheafAction.mk _ _
    congr 1
  simp only [Pseudofunctor.comp, PrelaxFunctor.comp]
  congr 1
  · funext x
    exact (Pseudofunctor.toPseudofunctor_comp_comp_mapId g q F x).symm
  · funext x y z f h
    exact (Pseudofunctor.toPseudofunctor_comp_comp_mapComp g q F f h).symm

end HodgeAtoms
