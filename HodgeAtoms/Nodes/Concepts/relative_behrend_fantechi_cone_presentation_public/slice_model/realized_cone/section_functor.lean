module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.section_total

/-!
# Functors to the category of sections of a sheaf

A functor from a category `Z` to the category of sections of a sheaf `B` is a functor `f` from `Z` to
the site together with a compatible family of sections of `B` over the objects `f z`.
-/

public section

universe w v u

open CategoryTheory Bicategory Opposite

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

/-- A compatible family of sections of `B` along a functor `f` to the site gives a functor to the
category of sections of `B` which lies over `f`. -/
theorem exists_sectionFunctor {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (B : Sheaf J AddCommGrpCat.{w}) {Z : Type*} [Category* Z] (f : Z ⥤ C)
    (t : ∀ z, B.obj.obj (op (f.obj z)))
    (ht : ∀ {z z' : Z} (φ : z ⟶ z'), B.obj.map (f.map φ).op (t z') = t z) :
    ∃ s : Z ⥤ Pseudofunctor.CoGrothendieck SectionsOf(B),
      s ⋙ Pseudofunctor.CoGrothendieck.forget _ = f ∧
      ∀ z, HEq (pt (B.obj ⋙ forget AddCommGrpCat) (T := (s.obj z).base) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op (s.obj z).base⟩) from (s.obj z).fiber).down) (t z) := by
  let o (z : Z) : Pseudofunctor.CoGrothendieck SectionsOf(B) :=
    ⟨f.obj z, ULift.up (ULift.up (Discrete.mk (t z)))⟩
  let μ {z z' : Z} (φ : z ⟶ z') : o z ⟶ o z' := ⟨f.map φ, ⟨⟨(ht φ).symm⟩⟩⟩
  exact ⟨{ obj := o
           map := μ
           map_id := fun z => sectionTotal_hom_ext B _ _ (f.map_id z)
           map_comp := fun φ ψ => sectionTotal_hom_ext B _ _ (f.map_comp φ ψ) }, rfl,
    fun z => HEq.rfl⟩

end HodgeAtoms.Stack
