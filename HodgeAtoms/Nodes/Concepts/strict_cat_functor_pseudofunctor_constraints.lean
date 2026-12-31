module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v w u z

/-- The identity and composition comparisons in the Cat-valued
pseudofunctor used in the torsor Grothendieck construction are the
transports for the ordinary functor laws. -/
@[blueprint "strict_cat_functor_pseudofunctor_constraints"]
theorem strictCatFunctorPseudofunctorConstraints {C : Type u} [Category.{v} C]
    (F : C ⥤ Cat.{w,z}) :
    let P := F.toPseudofunctor.comp (𝟭 Cat.{w,z}).toPseudofunctor'
    (∀ x : C, P.mapId ⟨x⟩ = eqToIso (F.map_id x)) ∧
    ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      P.mapComp f.toLoc g.toLoc = eqToIso (F.map_comp f g) := by
  intro P
  let J := (𝟭 Cat.{w,z}).toPseudofunctor'
  have transport {a b : LocallyDiscrete Cat.{w,z}} {f g : a ⟶ b} (e : f = g) :
      J.map₂ (eqToHom e) = eqToHom (congrArg J.map e) :=
    J.toPrelaxFunctor.map₂_eqToHom f g e
  constructor
  · intro x
    apply Iso.ext
    let h := congrArg (fun t : F.obj x ⟶ F.obj x => t.toLoc) (F.map_id x)
    change J.map₂ (eqToHom h) ≫ eqToHom rfl = eqToHom (F.map_id x)
    rw [transport, eqToHom_trans]
    rfl
  · intro x y z f g
    apply Iso.ext
    let h := congrArg (fun t : F.obj x ⟶ F.obj z => t.toLoc) (F.map_comp f g)
    change J.map₂ (eqToHom h) ≫ eqToHom rfl = eqToHom (F.map_comp f g)
    rw [transport, eqToHom_trans]
    rfl

end HodgeAtoms
