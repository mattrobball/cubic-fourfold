module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
import Mathlib.CategoryTheory.Groupoid.Basic

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v w

/-- Inverting fibre arrows carries vertical centrality to the reversed presentation. -/
theorem coGrothReverse_comm_vertical {C : Type*} [Category* C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w}) [∀ U, IsGroupoid (Z.obj U)]
    {x : Z.CoGrothendieck} (t : x ⟶ x)
    (ht : ∀ m : x ⟶ x, m.base = 𝟙 x.base → t ≫ m = m ≫ t)
    (n : (⟨op x.base, x.fiber⟩ : Z.Grothendieck) ⟶ ⟨op x.base, x.fiber⟩)
    (hn : n.base = 𝟙 (op x.base)) :
    coGrothReverse Z t ≫ n = n ≫ coGrothReverse Z t := by
  rcases n with ⟨b, a⟩
  change b = 𝟙 (op x.base) at hn
  subst b
  let m : x ⟶ x := ⟨𝟙 x.base, inv a⟩
  have he : coGrothReverse Z m =
      (⟨𝟙 (op x.base), a⟩ : (⟨op x.base, x.fiber⟩ : Z.Grothendieck) ⟶ ⟨op x.base, x.fiber⟩) := by
    rw [coGrothReverse_eq]
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    exact (Category.id_comp (inv (inv a))).trans IsIso.inv_inv
  have hc := congrArg (coGrothReverse Z) (ht m rfl).symm
  rw [coGrothReverse_comp, coGrothReverse_comp, he] at hc
  exact hc

end HodgeAtoms.Stack
