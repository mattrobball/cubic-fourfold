module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Groupoid

public section

universe u v w z
open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
namespace HodgeAtoms

/-- Membership after restriction is measured by the sieve of arrows to the
target object from the image in the total category. -/
theorem coGrothendieck_image_sieve
    {C : Type u} [Category.{v} C]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z}}
    (f : F ⟶ G) (hG : ∀ T : C, IsGroupoid (G.obj ⟨op T⟩))
    (y : G.CoGrothendieck) (V : C) (u : V ⟶ y.base) :
    (f.app ⟨op V⟩).toFunctor.essImage ((G.map u.op.toLoc).toFunctor.obj y.fiber) ↔
      ∃ (x : F.CoGrothendieck) (a : (map f).obj x ⟶ y) (r : V ⟶ x.base),
        r ≫ a.base = u := by
  constructor
  · rintro ⟨x, ⟨i⟩⟩
    exact ⟨⟨V, x⟩, ⟨u, i.hom⟩, 𝟙 V, Category.id_comp _⟩
  · rintro ⟨x, a, r, rfl⟩
    let b : F.CoGrothendieck := ⟨V, (F.map r.op.toLoc).toFunctor.obj x.fiber⟩
    let l : b ⟶ x := ⟨r, 𝟙 _⟩
    let m : (map f).obj b ⟶ y := (map f).map l ≫ a
    let t : (f.app ⟨op V⟩).toFunctor.obj b.fiber ⟶
        (G.map (r ≫ a.base).op.toLoc).toFunctor.obj y.fiber := m.fiber
    have := hG V
    have : IsIso t := IsGroupoid.all_isIso t
    exact ⟨b.fiber, ⟨asIso t⟩⟩

end HodgeAtoms
