module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Comparing the 2-fibre products of `f`, of `g` and of the composite `f ≫ g` -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w v₁ u₁

attribute [local instance] CategoryTheory.uliftCategory

section General

variable {D : Type u₁} [Category.{v₁} D]
  {A B C H : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v, w}}
  (f : A.StrongTrans B) (g : B.StrongTrans C) (t : H.StrongTrans C)


/-- `compFibreToBase` commutes with restriction up to isomorphism. -/
def compFibreToBaseRestrict {A B C H : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v, max v w}}
    (f : A.StrongTrans B) (g : B.StrongTrans C) (t : H.StrongTrans C) {b b' : Dᵒᵖ} (v : b ⟶ b')
    (c : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (compFibreToBase f g t b').obj ((TauCeti.Stack.twoFiberProduct.map.{w, v} (f.vcomp g) t v).obj c) ≅
      (TauCeti.Stack.twoFiberProduct.map.{w, v} g t v).obj ((compFibreToBase f g t b).obj c) :=
  CategoricalPullback.mkIso ((Cat.Hom.toNatIso (f.naturality v.toLoc)).app c.fst) (Iso.refl _) (by
    have h₁ : ((TauCeti.Stack.twoFiberProduct.map.{w, v} g t v).obj ((compFibreToBase f g t b).obj c)).iso.hom = _ :=
      twoFibreProduct_map_obj_iso_hom.{v, w} g t v ((compFibreToBase f g t b).obj c)
    have h₂ : ((TauCeti.Stack.twoFiberProduct.map.{w, v} (f.vcomp g) t v).obj c).iso.hom = _ :=
      twoFibreProduct_map_obj_iso_hom.{v, w} (f.vcomp g) t v c
    have h₃ := Pseudofunctor.StrongTrans.comp_naturality_hom_app (F := A) (G := B) (H := C)
      f g v.toLoc c.fst
    change (g.app ⟨b'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{w, v} g t v).obj ((compFibreToBase f g t b).obj c)).iso.hom =
      ((TauCeti.Stack.twoFiberProduct.map.{w, v} (f.vcomp g) t v).obj c).iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
    rw [h₁, h₂, CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ (Category.comp_id _).symm
    erw [h₃]
    exact (Category.assoc _ _ _).symm)

end General






end HodgeAtoms.Stack
