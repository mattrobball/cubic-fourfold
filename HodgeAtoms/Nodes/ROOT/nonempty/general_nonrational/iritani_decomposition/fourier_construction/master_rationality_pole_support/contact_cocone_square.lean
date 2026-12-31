module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.grothendieck_eqbase_iso
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u v w z
theorem contact_cocone_square {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete C ⥤ᵖ Cat.{w,z}} {D : Type*} [Category* D]
    (K : F.Grothendieck ⥤ D)
    {x y x' y' b : F.Grothendieck} (hx : x = x') (hy : y = y')
    (p : x' ⟶ b) (m : y' ⟶ b) [IsIso m.fiber]
    (a : x.base ⟶ y.base) (hm : y'.base = b.base)
    (hp : p.base = eqToHom (congrArg Pseudofunctor.Grothendieck.base hx.symm) ≫
      a ≫ eqToHom ((congrArg Pseudofunctor.Grothendieck.base hy).trans hm))
    (hv : m.base = eqToHom hm)
    {s t : D} (i : s ⟶ K.obj x') (j : t ⟶ K.obj y') (d : s ⟶ t)
    (h : i ≫ K.map p = d ≫ j ≫ K.map m) :
    ∃ f : x ⟶ y, f.base = a ∧
      (i ≫ eqToHom (congrArg K.obj hx.symm)) ≫ K.map f =
        d ≫ j ≫ eqToHom (congrArg K.obj hy.symm) := by
  subst x' y'
  haveI := grothendieck_isIso_of_eqBase hm m hv
  refine ⟨p ≫ inv m, ?_, ?_⟩
  · have hi : (inv m).base = eqToHom hm.symm := by
      apply (cancel_mono (eqToHom hm)).mp
      rw [eqToHom_trans, eqToHom_refl, ← hv]
      exact congrArg Pseudofunctor.Grothendieck.Hom.base (IsIso.inv_hom_id m)
    change p.base ≫ (inv m).base = _
    rw [hi, hp, Category.assoc, Category.assoc, eqToHom_trans]
    simp
  · simp only [eqToHom_refl, Category.comp_id, K.map_comp]
    rw [← Category.assoc, h, Category.assoc, Category.assoc, ← K.map_comp,
      IsIso.hom_inv_id, K.map_id, Category.comp_id]

end HodgeAtoms.Stack
