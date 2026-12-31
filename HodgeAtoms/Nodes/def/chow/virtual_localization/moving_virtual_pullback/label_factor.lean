module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.precomp_ext

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w r

set_option backward.isDefEq.respectTransparency false in
/-- Detect a conjugated labelled loop by its base and its unlabelled image. -/
theorem trivialAction_factor_of_forget_eq {C : Type*} [Category* C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w})
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩)
    {y z : (trivialCoherentAction P F).action.Grothendieck}
    (i : y ≅ ⟨P.singleObjSection.toFunctor.obj (op U), x⟩)
    (p v : y ⟶ z)
    (hb : p.base = i.hom.base ≫
      (⟨𝟙 (op U), g⟩ : P.singleObjSection.toFunctor.obj (op U) ⟶
        P.singleObjSection.toFunctor.obj (op U)) ≫ i.inv.base ≫ v.base)
    (he : (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F).map p =
      (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F).map v) :
    let a := P.singleObjSection.toFunctor.obj (op U)
    let b : (trivialCoherentAction P F).action.Grothendieck := ⟨a, x⟩
    let l : b ⟶ b := ⟨⟨𝟙 (op U), g⟩, (F.mapId ⟨op U⟩).hom.toNatTrans.app x⟩
    p = i.hom ≫ l ≫ i.inv ≫ v := by
  let L := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F
  let b : (trivialCoherentAction P F).action.Grothendieck :=
    ⟨P.singleObjSection.toFunctor.obj (op U), x⟩
  let l : b ⟶ b := ⟨⟨𝟙 (op U), g⟩, (F.mapId ⟨op U⟩).hom.toNatTrans.app x⟩
  have hl : L.map l = 𝟙 (L.obj b) := rfl
  refine grothendieckPrecomp_hom_ext (Grothendieck.forget (deloopedPresheaf P)) F
    p (i.hom ≫ l ≫ i.inv ≫ v) hb ?_
  change L.map p = L.map (i.hom ≫ l ≫ i.inv ≫ v)
  rw [L.map_comp, L.map_comp l, hl, Category.id_comp, ← L.map_comp, i.hom_inv_id_assoc]
  exact he

end HodgeAtoms.Stack
