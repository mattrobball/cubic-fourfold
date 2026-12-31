module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.child1
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public section

universe v u v' u' w

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max v' w, max u' w}}
  (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
noncomputable def scalarActionComponent (c : C) :
    (scalarProdPseudofunctor O.obj P).obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩ where
  obj x := (L.scalar c x.1.as).obj x.2
  map {x y} f :=
    (L.scalar c x.1.as).map f.2 ≫
      eqToHom (congrArg (fun s => (L.scalar c s).obj y.2) (Discrete.eq_of_hom f.1))
  map_id x := by
    simp only [eqToHom_refl, Category.comp_id]
    exact (L.scalar c x.1.as).map_id x.2
  map_comp {x y z} f g := by
    obtain ⟨⟨s⟩, x⟩ := x
    obtain ⟨⟨t⟩, y⟩ := y
    obtain ⟨⟨r⟩, z⟩ := z
    obtain rfl : s = t := Discrete.eq_of_hom f.1
    obtain rfl : s = r := Discrete.eq_of_hom g.1
    rw [show (f ≫ g).2 = f.2 ≫ g.2 from rfl]
    simp




end HodgeAtoms
