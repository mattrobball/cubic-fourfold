module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_point_equiv
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {B : SchPseudofunctor.{u}} {S U T T' : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Comparison between restriction of a chart value and the value at a specified composite point. -/
def framePointRestriction (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (f : T' ⟶ T) (x : T ⟶ S) (y : T' ⟶ S) (h : y = f ≫ x) :
    (e.app ⟨op T'⟩).toFunctor.obj ⟨⟨y⟩⟩ ≅
      (B.map f.op.toLoc).toFunctor.obj ((e.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩) :=
  eqToIso (congrArg (fun z => (e.app ⟨op T'⟩).toFunctor.obj ⟨⟨z⟩⟩) h) ≪≫
    (Cat.Hom.toNatIso (e.naturality f.op.toLoc)).app ⟨⟨x⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a point of a two-fibre product conjugates its comparison by the two point restriction maps. -/
theorem frameIsoRestriction (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (t : (schemeStack U).toSchPseudofunctor ⟶ B)
    (f : T' ⟶ T) (x : T ⟶ S) (y : T' ⟶ S) (h : y = f ≫ x)
    (p : T ⟶ U) (q : T' ⟶ U) (k : q = f ≫ p)
    (i : (e.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅ (t.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)
    (j : (e.app ⟨op T'⟩).toFunctor.obj ⟨⟨y⟩⟩ ≅ (t.app ⟨op T'⟩).toFunctor.obj ⟨⟨q⟩⟩)
    (w : (⟨⟨⟨y⟩⟩,⟨⟨q⟩⟩,j⟩ : twoFiberProduct.Fiber.{u+1,u} e t (op T')) =
      (twoFiberProduct.map.{u+1,u} e t f.op).obj ⟨⟨⟨x⟩⟩,⟨⟨p⟩⟩,i⟩) :
    j = framePointRestriction e f x y h ≪≫ (B.map f.op.toLoc).toFunctor.mapIso i ≪≫
      (framePointRestriction t f p q k).symm := by
  subst y q
  have dep {r s : twoFiberProduct.Fiber.{u+1,u} e t (op T')} (a : r = s) :
      HEq r.iso.hom s.iso.hom := by cases a; rfl
  have hw := (dep w).trans (twoFibreProduct_map_obj_iso_hom.{u,u+1} e t f.op
    ⟨⟨⟨x⟩⟩,⟨⟨p⟩⟩,i⟩).heq
  apply Iso.ext
  simp only [framePointRestriction, eqToIso_refl, Iso.refl_trans]
  exact eq_of_heq hw

end HodgeAtoms
