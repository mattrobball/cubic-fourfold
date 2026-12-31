module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.coh_assoc
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.coh_left
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.coh_right
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_hom_app
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_inv_app
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullId_hom_app

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁

namespace HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ### The slice extension -/

/-- The slice extension of a pseudofunctor `F` on `C/S`. Its category over `T` is the strict fibre of
`totalProj F` over `T`. Restriction along `h : T' ⟶ T` uses the Cartesian lifts of
the corresponding arrows in `C/S`.
Library material: offer upstream. -/
@[blueprint "def.stack_layer.slice_extension"]
def sliceExtension (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'} :=
  LocallyDiscrete.mkPseudofunctor (B₀ := Cᵒᵖ)
    (fun T => Cat.of (((totalProj F).Fiber T.unop)))
    (fun f => (SliceExtension.pull f.unop).toCatHom)
    (fun T => Cat.Hom.isoMk (SliceExtension.pullId T.unop))
    (fun f g => Cat.Hom.isoMk (SliceExtension.pullComp f.unop g.unop))
    (by
      intro _ _ _ _ f g h
      apply Cat.Hom₂.ext
      ext a
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.associator_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.id_comp]
      exact SliceExtension.coh_assoc f.unop g.unop h.unop a)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext a
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.leftUnitor_hom_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app, SliceExtension.pullId_hom_app,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      exact SliceExtension.coh_left f.unop a)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext a
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app,
        Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app, SliceExtension.pullId_hom_app,
        Functor.toCatHom_toFunctor, eqToHom_refl]
      exact (congrArg _ (Category.comp_id _)).trans (SliceExtension.coh_right f.unop a))

/-- The unit comparison of the slice extension at a fibre object is the
hom component of the unit comparison of the slice pullback. -/
theorem sliceExtension_mapId_hom_app
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} (V : LocallyDiscrete Cᵒᵖ)
    (a : (totalProj F).Fiber V.as.unop) :
    ((sliceExtension F).mapId V).hom.toNatTrans.app a =
      (SliceExtension.pullIdApp a).hom := rfl

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
