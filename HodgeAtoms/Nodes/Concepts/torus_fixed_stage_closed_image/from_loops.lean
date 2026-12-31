module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
  (ρ : H ⟶ G) {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
  (A : CoherentGroupPresheafAction G F) (U : C)

/-- A family of multiplicative loops compatible with restriction and lying over
the prescribed labels assembles into a homotopy fixed object. -/
theorem HomotopyFixedFiber.exists_of_loops
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (m : ∀ a : (Over U)ᵒᵖ, H.obj (op a.unop.left) → (Z.obj a ⟶ Z.obj a))
    (hone : ∀ a, m a 1 = 𝟙 _)
    (hmul : ∀ a s t, m a s ≫ m a t = m a (t * s))
    (hnat : ∀ ⦃a b⦄ (h : a ⟶ b) (t : H.obj (op a.unop.left)),
      m a t ≫ Z.map h = Z.map h ≫ m b ((H.map h.unop.left.op).hom t))
    (hb : ∀ a : FixedLabels H U, (Z.obj a.base).base = (fixedLabelsToAction ρ U).obj a)
    (hlabel : ∀ ⦃a b : FixedLabels H U⦄ (h : a ⟶ b),
      (Z.map h.base ≫ m b.base h.fiber).base =
        eqToHom (hb a) ≫ (fixedLabelsToAction ρ U).map h ≫ eqToHom (hb b).symm) :
    ∃ y : HomotopyFixedFiber ρ A U,
      (HomotopyFixedFiber.evaluate ρ A U).obj y = Z.obj (fixedLabelIdentity H U).base := by
  let L : FixedLabels H U ⥤ A.action.Grothendieck :=
    { obj := fun a => Z.obj a.base
      map := fun {a b} h => Z.map h.base ≫ m b.base h.fiber
      map_id := by
        intro a
        change Z.map (𝟙 a.base) ≫ m a.base 1 = _
        rw [Z.map_id, hone, Category.id_comp]
      map_comp := by
        intro a b c f g
        let s : H.obj (op b.base.unop.left) := f.fiber
        let t : H.obj (op c.base.unop.left) := g.fiber
        change Z.map (f.base ≫ g.base) ≫
            m c.base (t * (H.map g.base.unop.left.op).hom s * 1) =
          (Z.map f.base ≫ m b.base s) ≫ Z.map g.base ≫ m c.base t
        rw [mul_one, Z.map_comp, Category.assoc, Category.assoc,
          ← Category.assoc (m b.base s), hnat, Category.assoc, hmul] }
  have hL : L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U :=
    CategoryTheory.Functor.ext hb (fun _ _ h => hlabel h)
  refine ⟨HomotopyFixedFiber.mk ρ A U L hL, ?_⟩
  rw [HomotopyFixedFiber.evaluate_eq_inclusion_comp, Functor.comp_obj,
    HomotopyFixedFiber.inclusion_obj_mk]
  rfl

end HodgeAtoms
