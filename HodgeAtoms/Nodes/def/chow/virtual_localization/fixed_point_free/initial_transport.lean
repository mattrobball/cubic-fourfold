module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

/-- Transport a point at an initial index to a diagram of the total category.
The arrows from the original point remember which pullbacks have been chosen. -/
theorem exists_grothendieck_transport_from_initial
    {C D : Type*} [Category* C] [Category* D]
    (P : LocallyDiscrete C ⥤ᵖ Cat) [∀ c, IsGroupoid (P.obj c)]
    (J : D ⥤ C) {o : D} (ho : Limits.IsInitial o) (x : P.obj ⟨J.obj o⟩) :
    ∃ (B : D ⥤ P.Grothendieck) (h : B ⋙ Pseudofunctor.Grothendieck.forget P = J)
      (t : ∀ d, (⟨J.obj o, x⟩ : P.Grothendieck) ⟶ B.obj d),
      (∀ d, (t d).base ≫ eqToHom (Functor.congr_obj h d) = J.map (ho.to d)) ∧
      ∀ {d e} (f : d ⟶ e), t d ≫ B.map f = t e := by
  let a : P.Grothendieck := ⟨J.obj o, x⟩
  let u (d : D) := J.map (ho.to d)
  let b (d : D) : P.Grothendieck := ⟨J.obj d, (P.map (u d).toLoc).toFunctor.obj x⟩
  let t (d : D) : a ⟶ b d := ⟨u d, 𝟙 _⟩
  have he {d e : D} (f : d ⟶ e) : u d ≫ J.map f = u e :=
    (J.map_comp _ _).symm.trans (congrArg J.map (ho.hom_ext _ _))
  let m {d e : D} (f : d ⟶ e) : b d ⟶ b e :=
    ⟨J.map f, (P.mapComp (u d).toLoc (J.map f).toLoc).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun g : J.obj o ⟶ J.obj e => (P.map g.toLoc).toFunctor.obj x) (he f))⟩
  have ht {d e : D} (f : d ⟶ e) : t d ≫ m f = t e := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (he f) ?_
    have cancel {M N : Cat} (L : M ⥤ N) (y : M) {z w : N} (e : z ≅ L.obj y)
        (p : w = z) (q : z = w) :
        eqToHom p ≫ e.hom ≫ L.map (𝟙 y) ≫ e.inv ≫ eqToHom q = 𝟙 w := by
      subst p
      rw [L.map_id, Category.id_comp, e.hom_inv_id_assoc, eqToHom_refl, Category.id_comp]
    exact cancel (P.map (J.map f).toLoc).toFunctor ((P.map (u d).toLoc).toFunctor.obj x)
      ((Cat.Hom.toNatIso (P.mapComp (u d).toLoc (J.map f).toLoc)).app x)
      (congrArg (fun g : J.obj o ⟶ J.obj e => (P.map g.toLoc).toFunctor.obj x) (he f).symm)
      (congrArg (fun g : J.obj o ⟶ J.obj e => (P.map g.toLoc).toFunctor.obj x) (he f))
  let B : D ⥤ P.Grothendieck :=
    { obj := b
      map := fun f => m f
      map_id := fun d => groth_cancel (t d) _ _ (J.map_id d)
        ((ht _).trans (Category.comp_id _).symm)
      map_comp := fun f g => groth_cancel (t _) _ _ (J.map_comp f g)
        (by rw [ht, ← Category.assoc, ht, ht]) }
  exact ⟨B, rfl, t, fun d => Category.comp_id _, fun f => ht f⟩

end HodgeAtoms
