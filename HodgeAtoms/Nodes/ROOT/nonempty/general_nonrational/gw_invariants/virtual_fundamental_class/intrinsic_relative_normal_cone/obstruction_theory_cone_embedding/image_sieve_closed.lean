module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_sieve_fibre

public section

universe u v w z
open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
namespace HodgeAtoms

/-- A factorisation criterion on the fibres cuts out the projected image
sieve if the defining arrow lifts to the slice up to isomorphism. -/
theorem image_sieve_factorization
    {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z}}
    (f : F ⟶ G) (hG : ∀ T : C, IsGroupoid (G.obj ⟨op T⟩))
    (p : C ⥤ D) (y : G.CoGrothendieck)
    (hp : (Over.post (X := y.base) p).EssSurj)
    {Z : D} (i : Z ⟶ p.obj y.base)
    (hi : ∀ (W : C) (l : W ⟶ y.base),
      (f.app ⟨op W⟩).toFunctor.essImage ((G.map l.op.toLoc).toFunctor.obj y.fiber) ↔
        ∃ c : p.obj W ⟶ Z, c ≫ i = p.map l)
    (V : D) (u : V ⟶ p.obj y.base) :
    (∃ (x : F.CoGrothendieck) (a : (map f).obj x ⟶ y) (r : V ⟶ p.obj x.base),
        r ≫ p.map a.base = u) ↔ ∃ b : V ⟶ Z, b ≫ i = u := by
  constructor
  · rintro ⟨x, a, r, rfl⟩
    obtain ⟨c, hc⟩ := (hi x.base a.base).1
      ((coGrothendieck_image_sieve f hG y x.base a.base).2 ⟨x, a, 𝟙 _, Category.id_comp _⟩)
    exact ⟨r ≫ c, by rw [Category.assoc, hc]⟩
  · rintro ⟨b, rfl⟩
    let P := Over.post (X := y.base) p
    let W := P.objPreimage (Over.mk i)
    let e : P.obj W ≅ Over.mk i := P.objObjPreimageIso _
    have he : e.hom.left ≫ i = p.map W.hom := Over.w e.hom
    have he' : e.inv.left ≫ p.map W.hom = i := Over.w e.inv
    obtain ⟨x, a, r, hr⟩ := (coGrothendieck_image_sieve f hG y W.left W.hom).1
      ((hi W.left W.hom).2 ⟨_, he⟩)
    let t : x.base ⟶ y.base := a.base
    have ht : p.map r ≫ p.map t = p.map W.hom :=
      (p.map_comp r t).symm.trans (congrArg p.map hr)
    refine ⟨x, a, b ≫ e.inv.left ≫ p.map r, ?_⟩
    change (b ≫ e.inv.left ≫ p.map r) ≫ p.map t = _
    rw [Category.assoc, Category.assoc, ht, he']

end HodgeAtoms
