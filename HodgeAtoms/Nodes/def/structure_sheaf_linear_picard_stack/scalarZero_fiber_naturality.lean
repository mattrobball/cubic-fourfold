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

theorem scalarZero_fiber_naturality {c d : C} (f : d ⟶ c)
    {p : P.obj ⟨op d⟩} {q : P.obj ⟨op c⟩}
    (v : p ⟶ (P.map f.op.toLoc).toFunctor.obj q) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
      (P.map g).toFunctor.Monoidal)
    (((L.scalar d 0).map v ≫
        eqToHom (congrArg
          (fun r => (L.scalar d r).obj ((P.map f.op.toLoc).toFunctor.obj q))
          (map_zero (O.obj.map f.op).hom).symm)) ≫
        (L.scalarRestriction f 0).inv.app q) ≫
      (P.map f.op.toLoc).toFunctor.map ((L.scalarZero c).hom.app q) =
    (L.scalarZero d).hom.app p ≫ Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
    (P.map g).toFunctor.Monoidal)
  apply (cancel_mono (Functor.OplaxMonoidal.η (P.map f.op.toLoc).toFunctor)).mp
  simp only [Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]
  rw [← L.restriction_zero f q]
  simp only [Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simpa only [Monoidal.tensorUnit_map] using (L.scalarZero d).hom.naturality v

end HodgeAtoms.StructureSheafLinearPicardStack
