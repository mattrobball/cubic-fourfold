module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.space_representation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u


theorem twoFibrePair_map {A B C T : SchPseudofunctor.{u}}
    (p : A ⟶ B) (q : C ⟶ B) (h : T ⟶ B)
    {W D : Scheme.{u}} (d : D ⟶ W)
    (x : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p h (op W))
    (z : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} q h (op W)) (e : x.snd = z.snd) :
    let x' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h d.op).obj x
    let z' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q h d.op).obj z
    let r := (T.map d.op.toLoc).toFunctor
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q d.op).obj
      ⟨x.fst, z.fst, x.iso ≪≫ (h.app ⟨op W⟩).toFunctor.mapIso (eqToIso e) ≪≫ z.iso.symm⟩ =
    ⟨x'.fst, z'.fst, x'.iso ≪≫ (h.app ⟨op D⟩).toFunctor.mapIso
      (eqToIso (congrArg r.obj e)) ≪≫ z'.iso.symm⟩ := by
  rcases x with ⟨a, t, i⟩
  rcases z with ⟨c, s, j⟩
  change t = s at e
  subst s
  let u := (Cat.Hom.toNatIso (p.naturality d.op.toLoc)).app a
  let v := (Cat.Hom.toNatIso (q.naturality d.op.toLoc)).app c
  let w := (Cat.Hom.toNatIso (h.naturality d.op.toLoc)).app t
  let r := (B.map d.op.toLoc).toFunctor
  let H := (h.app ⟨op W⟩).toFunctor
  let K := (h.app ⟨op D⟩).toFunctor
  let t' := (T.map d.op.toLoc).toFunctor.obj t
  have he : u ≪≫ r.mapIso (i ≪≫ H.mapIso (Iso.refl t) ≪≫ j.symm) ≪≫ v.symm =
      (u ≪≫ r.mapIso i ≪≫ w.symm) ≪≫ K.mapIso (Iso.refl t') ≪≫
        (v ≪≫ r.mapIso j ≪≫ w.symm).symm := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Iso.refl_hom, CategoryTheory.Functor.map_id,
      Functor.map_comp, Category.assoc]
    erw [r.map_id (H.obj t), K.map_id t', Category.id_comp, Category.id_comp,
      Iso.inv_hom_id_assoc]
  exact congrArg (fun l => (⟨(A.map d.op.toLoc).toFunctor.obj a,
    (C.map d.op.toLoc).toFunctor.obj c, l⟩ :
      TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p q (op D))) he

end HodgeAtoms.Stack
