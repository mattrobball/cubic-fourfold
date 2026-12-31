module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-! # The total category of sections of an abelian sheaf -/

public section

universe w v u

open CategoryTheory Bicategory Opposite

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

/-- Maps in the total category of sections of a sheaf are determined by their base. -/
theorem sectionTotal_hom_ext {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (B : Sheaf J AddCommGrpCat.{w}) {z z' : Pseudofunctor.CoGrothendieck SectionsOf(B)}
    (m m' : z ⟶ z') (h : m.base = m'.base) : m = m' := by
  obtain ⟨n, k⟩ := m
  obtain ⟨n', k'⟩ := m'
  obtain rfl : n = n' := h
  have hsub (b c : SectionsOf(B).obj ⟨op z.base⟩) : Subsingleton (b ⟶ c) := by
    let b' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op z.base⟩) from b).down
    let c' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op z.base⟩) from c).down
    change Subsingleton (ULift.{max u v} (b' ⟶ c'))
    have := instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (B.obj ⋙ forget AddCommGrpCat) b' c'
    infer_instance
  rw [(hsub _ _).elim k k']

/-- The section at the source of a map in the total category of sections is the restriction of the
section at the target. -/
theorem sectionTotal_hom_eq {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (B : Sheaf J AddCommGrpCat.{w}) {z z' : Pseudofunctor.CoGrothendieck SectionsOf(B)}
    (m : z ⟶ z') :
    pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z.base⟩) from z.fiber).down =
      B.obj.map m.base.op (pt (B.obj ⋙ forget AddCommGrpCat) (T := z'.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z'.base⟩) from z'.fiber).down) := by
  let b' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
    (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op z.base⟩) from z.fiber).down
  let c' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
    (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op z.base⟩) from
      (SectionsOf(B).map m.base.op.toLoc).toFunctor.obj z'.fiber).down
  exact hom_eq (B.obj ⋙ forget AddCommGrpCat) (show ULift.{max u v} (b' ⟶ c') from m.fiber).down

/-- A map of the base under which the sections correspond is the base of a map in the total
category of sections. -/
theorem exists_sectionTotal_hom {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (B : Sheaf J AddCommGrpCat.{w}) {z z' : Pseudofunctor.CoGrothendieck SectionsOf(B)}
    (n : z.base ⟶ z'.base)
    (h : pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z.base⟩) from z.fiber).down =
      B.obj.map n.op (pt (B.obj ⋙ forget AddCommGrpCat) (T := z'.base) (show ULift.{max u v}
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
        ⟨op z'.base⟩) from z'.fiber).down)) :
    ∃ m : z ⟶ z', m.base = n :=
  ⟨⟨n, ⟨⟨h⟩⟩⟩, rfl⟩

end HodgeAtoms.Stack
