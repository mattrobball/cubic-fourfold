module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the slice-inclusion comparison along a morphism of the base, stated for
arbitrary pseudofunctors and a general morphism `dhom`. -/
theorem hnat_iM_d_general
    (S : Scheme.{0})
    (M : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (H : SchPseudofunctor.{0})
    (iM : M ⟶ (((Over.forget S).op.toPseudofunctor).comp H))
    {T T' : Over S} (t : T' ⟶ T)
    {x Ξ : M.obj ⟨op T⟩} (dhom : x ⟶ Ξ) :
    ((Cat.Hom.toNatIso (iM.naturality t.op.toLoc)).app x).hom ≫
      ((H.map t.left.op.toLoc).toFunctor.map ((iM.app ⟨op T⟩).toFunctor.map dhom))
    = ((iM.app ⟨op T'⟩).toFunctor.map ((M.map t.op.toLoc).toFunctor.map dhom)) ≫
      ((Cat.Hom.toNatIso (iM.naturality t.op.toLoc)).app Ξ).hom := by
  have h := ((Cat.Hom.toNatIso (iM.naturality t.op.toLoc)).hom.naturality dhom)
  rw [CategoryTheory.Cat.Hom.comp_map, CategoryTheory.Cat.Hom.comp_map] at h
  simp only [Iso.app_hom]
  exact h.symm

end HodgeAtoms.Stack
