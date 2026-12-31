module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack

/-!
# The data of the quotient stack `[B/A]` of a morphism of abelian sheaves

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, an object of `[B/A]`
is a torsor `P` under `A` (a `CategoryTheory.Sheaf.Torsor` under the sheaf of groups underlying
`A`, `CategoryTheory.abelianSheafToGrpSheaf`) together with a natural map `f : P → B` of sheaves
of sets with `f (a • p) = d a + f p`. Morphisms are isomorphisms of torsors commuting with the maps
to `B`. Over an object `U` the objects live on the slice site `J.over U`; restriction along
`g : V ⟶ U` is `GrothendieckTopology.overMapPullback` on the underlying sheaves.

This restates, on the TauCeti torsors, the data of the project's old
`abelian_quotient_stack` file (whose torsors were the project's own `SheafTorsor`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack


/-- An isomorphism of objects of `[B/A]`: an isomorphism of the underlying `A`-torsors that
commutes with the maps to `B`. -/
@[ext, blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.quotient_isomorphism"]
structure QuotientIso {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    (x y : QuotientObject J A B d) where
  /-- The isomorphism of `A`-torsors. -/
  toIso : x.torsor ≅ y.torsor
  /-- It commutes with the maps to `B`. -/
  compatible : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
    y.toB X (toIso.hom.hom.hom.app (op X) p) = x.toB X p


/-- The category of objects of `[B/A]`, with the isomorphisms `QuotientIso` as morphisms. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.quotient_category"]
instance quotientCategory {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) :
    Category (QuotientObject J A B d) where
  Hom x y := QuotientIso x y
  id x := ⟨Iso.refl x.torsor, fun _ _ => rfl⟩
  comp {x y z} f g := ⟨f.toIso ≪≫ g.toIso, fun X p => by
    change z.toB X (g.toIso.hom.hom.hom.app (op X) (f.toIso.hom.hom.hom.app (op X) p)) = _
    rw [g.compatible, f.compatible]⟩
  id_comp f := QuotientIso.ext (by simp)
  comp_id f := QuotientIso.ext (by simp)
  assoc f g h := QuotientIso.ext (by simp)

/-- The category of objects of `[B/A]` is a groupoid: the inverse of `(e, _)` is `e⁻¹`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.quotient_groupoid"]
instance quotientGroupoid {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) :
    Groupoid (QuotientObject J A B d) where
  toCategory := quotientCategory J A B d
  inv {x y} f := ⟨f.toIso.symm, fun X q => by
    have hi : f.toIso.hom.hom.hom.app (op X) (f.toIso.inv.hom.hom.app (op X) q) = q :=
      congrArg (fun k : y.torsor ⟶ y.torsor => k.hom.hom.app (op X) q) f.toIso.inv_hom_id
    change x.toB X (f.toIso.inv.hom.hom.app (op X) q) = y.toB X q
    rw [← f.compatible X, hi]⟩
  inv_comp f := QuotientIso.ext f.toIso.symm_self_id
  comp_inv f := QuotientIso.ext f.toIso.self_symm_id


section Pullback







end Pullback

end HodgeAtoms.Stack
