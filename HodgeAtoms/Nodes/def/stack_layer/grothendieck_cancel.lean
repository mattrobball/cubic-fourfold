module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u w z r

namespace HodgeAtoms

/-- In a Grothendieck construction, a morphism whose fiber over its target lies in a
groupoid can be cancelled on the left against morphisms with equal base components. -/
lemma groth_cancel {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {a b c : Pseudofunctor.Grothendieck P} (f : a ⟶ b) (g g' : b ⟶ c) (hb : g.base = g'.base)
    [IsGroupoid (P.obj ⟨b.base⟩)] (h : f ≫ g = f ≫ g') : g = g' := by
  rcases g with ⟨gb, gf⟩
  rcases g' with ⟨gb', gf'⟩
  dsimp only at hb
  subst hb
  have hc := Pseudofunctor.Grothendieck.Hom.congr h
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl] at hc
  erw [Category.id_comp] at hc
  have hc' := (cancel_epi _).1 ((cancel_epi _).1 hc)
  rw [hc']

/-- Every fiber of the action pseudofunctor is a groupoid. -/
lemma action_fiber_isGroupoid {C : Type u} [Category C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (x : Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) :
    IsGroupoid (A.action.obj ⟨x⟩) := by
  obtain ⟨V, s⟩ := x
  have hx : (⟨V, s⟩ : Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) =
      G.singleObjSection.toFunctor.obj V := rfl
  rw [hx]
  have h : F.obj ⟨V⟩ = A.action.obj ⟨G.singleObjSection.toFunctor.obj V⟩ :=
    congrArg (fun P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} => P.obj ⟨V⟩) A.restrict.symm
  exact h ▸ hF V

end HodgeAtoms
