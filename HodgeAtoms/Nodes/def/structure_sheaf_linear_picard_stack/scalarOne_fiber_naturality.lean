module

public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack

public section

open CategoryTheory Opposite

universe v u v' u' w

namespace HodgeAtoms.StructureSheafLinearPicardStack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (L : StructureSheafLinearPicardStack J O P)

theorem scalarOne_fiber_naturality {c d : C} (f : d ⟶ c)
    {p : P.obj ⟨op d⟩} {q : P.obj ⟨op c⟩}
    (v : p ⟶ (P.map f.op.toLoc).toFunctor.obj q) :
    v ≫ (P.map f.op.toLoc).toFunctor.map ((L.scalarOne c).inv.app q) =
      (L.scalarOne d).inv.app p ≫
        (((L.scalar d 1).map v ≫
          eqToHom (congrArg
            (fun r => (L.scalar d r).obj ((P.map f.op.toLoc).toFunctor.obj q))
            (map_one (O.obj.map f.op).hom).symm)) ≫
          (L.scalarRestriction f 1).inv.app q) := by
  apply (cancel_mono ((P.map f.op.toLoc).toFunctor.map ((L.scalarOne c).hom.app q))).mp
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  rw [← L.restriction_one f q]
  simp only [Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [(L.scalarOne d).hom.naturality v, Iso.inv_hom_id_app_assoc, Functor.id_map]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.StructureSheafLinearPicardStack
