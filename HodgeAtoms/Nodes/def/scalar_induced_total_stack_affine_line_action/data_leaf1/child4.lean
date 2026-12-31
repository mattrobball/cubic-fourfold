module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

universe v u v' u' w

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms

/-- The scalar action respects the identity restriction comparison. -/
@[blueprint "def.scalar_induced_total_stack_affine_line_action.data_leaf1.child4"]
theorem scalarTotalAction_id_fiber
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{w}} {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (L : StructureSheafLinearPicardStack J O P)
    (c : C) (s : O.obj.obj (op c)) (p : P.obj ⟨op c⟩) :
    (L.scalar c s).map ((P.mapId ⟨op c⟩).inv.toNatTrans.app p) ≫
      eqToHom (congrArg
        (fun a => (L.scalar c a).obj ((P.map (𝟙 c).op.toLoc).toFunctor.obj p))
        (O.obj.map_id_apply (op c) s).symm) ≫
      (L.scalarRestriction (𝟙 c) s).inv.app p =
    (P.mapId ⟨op c⟩).inv.toNatTrans.app ((L.scalar c s).obj p) := by
  let mIso := (Cat.Hom.toNatIso (P.mapId ⟨op c⟩)).app p
  let mSiso := (Cat.Hom.toNatIso (P.mapId ⟨op c⟩)).app ((L.scalar c s).obj p)
  let eIso : (L.scalar c ((O.obj.map (𝟙 (op c))).hom s)).obj
      ((P.map (𝟙 c).op.toLoc).toFunctor.obj p) ≅
      (L.scalar c s).obj ((P.map (𝟙 c).op.toLoc).toFunctor.obj p) :=
    eqToIso (congrArg (fun r => (L.scalar c r).obj
      ((P.map (𝟙 c).op.toLoc).toFunctor.obj p)) (O.obj.map_id_apply (op c) s)
    )
  let BIso := (L.scalarRestriction (𝟙 c) s).app p ≪≫ eIso ≪≫
    (L.scalar c s).mapIso mIso
  have hhom : BIso.hom = mSiso.hom := by
    change (L.scalarRestriction (𝟙 c) s).hom.app p ≫
      eqToHom (congrArg (fun r => (L.scalar c r).obj
        ((P.map (𝟙 c).op.toLoc).toFunctor.obj p)) (O.obj.map_id_apply (op c) s)) ≫
      (L.scalar c s).map ((P.mapId ⟨op c⟩).hom.toNatTrans.app p) =
      (P.mapId ⟨op c⟩).hom.toNatTrans.app ((L.scalar c s).obj p)
    exact L.restriction_id c s p
  have hIso : BIso = mSiso := CategoryTheory.Iso.ext hhom
  rw [← CategoryTheory.Iso.app_inv]
  simpa [BIso, mIso, mSiso, eIso, CategoryTheory.eqToIso] using
    congrArg (fun i : _ ≅ _ => i.inv) hIso

end HodgeAtoms
