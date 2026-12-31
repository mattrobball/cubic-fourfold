module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site

@[expose] public section

universe v u v' u' w

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max v' w, max u' w}}
  (L : StructureSheafLinearPicardStack J O P)


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def scalarActionRestriction {c d : C} (f : d ⟶ c) :
    scalarActionComponent L c ⋙ (P.map f.op.toLoc).toFunctor ≅
      ((scalarProdPseudofunctor O.obj P).map f.op.toLoc).toFunctor ⋙ scalarActionComponent L d :=
  NatIso.ofComponents (fun x => (L.scalarRestriction f x.1.as).app x.2) (by
    intro x y h
    obtain ⟨⟨s⟩, x⟩ := x
    obtain ⟨⟨t⟩, y⟩ := y
    obtain rfl : s = t := Discrete.eq_of_hom h.1
    change
      (P.map f.op.toLoc).toFunctor.map ((L.scalar c s).map h.2 ≫ eqToHom rfl) ≫
          (L.scalarRestriction f s).hom.app y =
        (L.scalarRestriction f s).hom.app x ≫
          ((L.scalar d (O.obj.map f.op s)).map
            ((P.map f.op.toLoc).toFunctor.map h.2) ≫ eqToHom rfl)
    simpa only [Functor.comp_obj, Functor.comp_map, eqToHom_refl, Category.comp_id] using
      (L.scalarRestriction f s).hom.naturality h.2)



end HodgeAtoms
