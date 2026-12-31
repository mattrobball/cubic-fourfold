module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_reindex
public import Mathlib.CategoryTheory.Category.Quiv

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Čech level projections commute with reindexing via the identity on the common object. -/
@[blueprint "relative_cech_augmentation"]
def relativeCechLevelProjectionReindex {I J : Type} (r : J → I) (f : F ⟶ G) (t : H ⟶ G) :
    relativeCechReindex r f t ≫
        TauCeti.Stack.twoFiberProduct.fst.{z, w} (f ≫ relativeCechPowerDiagonal J G) (relativeCechPowerHom J t) ≅
      TauCeti.Stack.twoFiberProduct.fst.{z, w} (f ≫ relativeCechPowerDiagonal I G) (relativeCechPowerHom I t) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b k
    ext x
    let y := ((F.map k).toFunctor.obj x.fst)
    change 𝟙 y ≫ 𝟙 y =
      (𝟙 y ≫ 𝟙 y ≫ 𝟙 y ≫ 𝟙 y ≫ 𝟙 y) ≫ (F.map k).toFunctor.map (𝟙 x.fst)
    rw [(F.map k).toFunctor.map_id]
    repeat erw [Category.id_comp])

end HodgeAtoms.Stack
