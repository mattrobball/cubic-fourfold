module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Extending an isomorphism from a slice recovers its prescribed components on the inclusion. -/
theorem strongTransIsoOfSliceRestriction_hom_app {S : Scheme.{0}}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    (hi : IsSliceInclusion.{1, 0, w, 1} Q i)
    {f₁ f₂ : sliceExtension Q ⟶ Z}
    (η : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f₁ ≅
      i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f₂)
    (T : Scheme.{0}) (g : T ⟶ S) (q : Q.obj ⟨op (Over.mk g)⟩) :
    ((strongTransIsoOfSliceRestriction hi η).hom.as.app ⟨op T⟩).toNatTrans.app
      ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) =
    (η.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app q := by
  let F := (f₁.app ⟨op T⟩).toFunctor
  let G := (f₂.app ⟨op T⟩).toFunctor
  let α : F ⟶ G := ((strongTransIsoOfSliceRestriction hi η).hom.as.app ⟨op T⟩).toNatTrans
  have aux {x y : (sliceExtension Q).obj ⟨op T⟩} (h : x = y)
      (m : F.obj x ⟶ G.obj x)
      (hm : α.app y = F.map (eqToHom h.symm) ≫ m ≫ G.map (eqToHom h)) :
      α.app x = m := by
    subst y
    rw [eqToHom_refl, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at hm
    exact hm
  let h := congrArg (fun E => E.obj q) (hi.choose (Over.mk g))
  let t := (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
  let m := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η t)).app q).hom
  have hm : m = (η.hom.as.app t).toNatTrans.app q :=
    congrArg (fun φ => φ.toNatTrans.app q) (Pseudofunctor.StrongTrans.isoApp_hom η t)
  refine (aux h m ?_).trans hm
  have unit {a b : (sliceExtension Q).obj ⟨op T⟩} (z : F.obj a ⟶ G.obj b) :
      F.map (eqToHom (rfl : a = a)) ≫ z ≫ G.map (eqToHom (rfl : b = b)) = z := by
    rw [eqToHom_refl, eqToHom_refl, F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  exact unit (F.map (eqToHom h.symm) ≫ m ≫ G.map (eqToHom h))

end HodgeAtoms.Stack
