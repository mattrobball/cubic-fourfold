module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

/-! # Points of a stack in the total category of an action on it

For a coherent action `A` of a presheaf of groups on `F`, a point of `F` gives a point of the
total category of `A` with the unit label, contravariantly in the point. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

universe r w z v u

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- Points of `F` as points with the unit label of the total category of an action on `F`: the
section functor of the action pseudofunctor along the unit labels, transported along the equality
`A.restrict` from points of the restriction of the action to points of `F`. -/
@[blueprint "action_section_functor"]
def actionSectionFunctor (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    F.CoGrothendieckᵒᵖ ⥤ A.action.Grothendieck :=
  haveI : ∀ b, IsGroupoid (A.action.obj b) :=
    fun b => action_fiber_isGroupoid A hF b.as
  cast (congrArg (fun P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} =>
      P.CoGrothendieckᵒᵖ ⥤ A.action.Grothendieck) A.restrict)
    (Stack.grothSectionFunctor A.action G.singleObjSection.toFunctor)

/-- The section functor covers the unit section of the labels. -/
theorem actionSectionFunctor_forget (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    actionSectionFunctor A hF ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Pseudofunctor.CoGrothendieck.forget F).op ⋙ G.singleObjSection.toFunctor := by
  obtain ⟨act, rfl⟩ := A
  haveI : ∀ b, IsGroupoid (act.obj b) :=
    fun b => action_fiber_isGroupoid ⟨act, rfl⟩ hF b.as
  exact Stack.grothSectionFunctor_forget act G.singleObjSection.toFunctor

/-- A point with the unit label is vertically isomorphic to the image of `x` exactly when its
fibre part is isomorphic to `x`. -/
@[blueprint "action_section_functor_fibre_isomorphism"]
theorem nonempty_fiberIso_iff_actionSectionFunctor (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (a : A.action.Grothendieck) (U : C)
    (x : F.obj ⟨op U⟩) (h : a.base = G.singleObjSection.toFunctor.obj (op U))
    (h' : A.action.obj ⟨a.base⟩ = F.obj ⟨op U⟩) :
    Nonempty ((eqToHom h').toFunctor.obj a.fiber ≅ x) ↔
      ∃ i : a ≅ (actionSectionFunctor A hF).obj (op ⟨U, x⟩), i.hom.base =
        eqToHom (h.trans (Functor.congr_obj (actionSectionFunctor_forget A hF) (op ⟨U, x⟩)).symm) := by
  obtain ⟨act, rfl⟩ := A
  haveI : ∀ b, IsGroupoid (act.obj b) :=
    fun b => action_fiber_isGroupoid ⟨act, rfl⟩ hF b.as
  exact Stack.nonempty_fiberIso_iff_grothSectionFunctor act G.singleObjSection.toFunctor a U x h h'

/-- An arrow between values of the section functor, over the image of an arrow of the base, is the
image of exactly one arrow over that arrow. -/
theorem actionSectionFunctor_existsUnique_map (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) {z z' : F.CoGrothendieck} (g : z.base ⟶ z'.base)
    (k : (actionSectionFunctor A hF).obj (op z') ⟶ (actionSectionFunctor A hF).obj (op z))
    (hk : k.base ≫ eqToHom (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z)) =
      eqToHom (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z')) ≫
        G.singleObjSection.toFunctor.map g.op) :
    ∃! h : z ⟶ z', h.base = g ∧ (actionSectionFunctor A hF).map h.op = k := by
  obtain ⟨act, rfl⟩ := A
  haveI : ∀ b, IsGroupoid (act.obj b) :=
    fun b => action_fiber_isGroupoid ⟨act, rfl⟩ hF b.as
  exact Stack.grothSectionFunctor_existsUnique_map act G.singleObjSection.toFunctor g k hk

end HodgeAtoms
