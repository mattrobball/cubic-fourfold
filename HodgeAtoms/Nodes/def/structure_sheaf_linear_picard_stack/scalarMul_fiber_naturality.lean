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

theorem scalarMul_fiber_naturality {c d : C} (f : d ⟶ c)
    {p : P.obj ⟨op d⟩} {q : P.obj ⟨op c⟩}
    (v : p ⟶ (P.map f.op.toLoc).toFunctor.obj q)
    {s t : O.obj.obj (op c)} {s' t' : O.obj.obj (op d)}
    (hs : s' = O.obj.map f.op s) (ht : t' = O.obj.map f.op t) :
    let F := (P.map f.op.toLoc).toFunctor
    let h := (congrArg₂ (· * ·) hs ht).trans (map_mul (O.obj.map f.op).hom s t).symm
    let w := ((L.scalar d t').map v ≫
      eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj q)) ht)) ≫
      (L.scalarRestriction f t).inv.app q
    (((L.scalar d (s' * t')).map v ≫
        eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj q)) h)) ≫
      (L.scalarRestriction f (s * t)).inv.app q) ≫ F.map ((L.scalarMul c s t).hom.app q) =
    (L.scalarMul d s' t').hom.app p ≫
      (((L.scalar d s').map w ≫
        eqToHom (congrArg (fun r => (L.scalar d r).obj (F.obj ((L.scalar c t).obj q))) hs)) ≫
        (L.scalarRestriction f s).inv.app ((L.scalar c t).obj q)) := by
  subst s' t'
  apply (cancel_mono ((L.scalarRestriction f s).hom.app ((L.scalar c t).obj q) ≫
    (L.scalar d (O.obj.map f.op s)).map ((L.scalarRestriction f t).hom.app q))).mp
  simp only [eqToHom_refl, Category.comp_id, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← L.restriction_mul f s t q]
  simp only [Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← (L.scalar d (O.obj.map f.op s)).map_comp
    ((L.scalarRestriction f t).inv.app q) ((L.scalarRestriction f t).hom.app q),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hμ := (L.scalarMul d (O.obj.map f.op s) (O.obj.map f.op t)).hom.naturality v
  exact hμ.trans (congrArg ((L.scalarMul d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app p ≫ ·)
    (Category.comp_id ((L.scalar d (O.obj.map f.op s)).map
      ((L.scalar d (O.obj.map f.op t)).map v))).symm)

end HodgeAtoms.StructureSheafLinearPicardStack
