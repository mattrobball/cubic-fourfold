module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_intertwines
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

universe v w r

set_option backward.isDefEq.respectTransparency false in
/-- The conjugacy equation for a canonical quotient cocone determines the central loop. -/
theorem trivialAction_cocone_intertwines {C : Type*} [Category* C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w})
    [∀ U, IsGroupoid (Z.obj U)]
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩)
    {X Y : Z.CoGrothendieck} (t : X ⟶ X) (m : Y ⟶ Y) (d : Y ≅ X)
    (hd : ∃ e, d.inv.base = eqToHom e)
    (ht : ∀ a : X ⟶ X, a.base = 𝟙 _ → t ≫ a = a ≫ t) :
    let b := P.singleObjSection.toFunctor.obj (op U)
    let y := (q.app ⟨b⟩).toFunctor.obj x
    let L : Z.CoGrothendieck := ⟨U, y⟩
    let l : L ⟶ L := ⟨𝟙 U, (trivialActionLabelIso P F Z q U g x).hom ≫
      (Z.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
    let A := (trivialCoherentAction P F).action
    let z : A.Grothendieck := ⟨b, x⟩
    let a : z ⟶ z := ⟨⟨𝟙 (op U), g⟩, (F.mapId ⟨op U⟩).hom.toNatTrans.app x⟩
    let K := Grothendieck.forget (deloopedPresheaf P)
    let J := Pseudofunctor.Grothendieck.map q ⋙ grothendieckPrecomp K Z
    ∀ (c : Y ≅ L), (∃ e, c.hom.base = eqToHom e) → c.inv ≫ m ≫ c.hom = l →
      ∀ {E W : A.Grothendieck} (i : E ≅ z) (v : E ⟶ W)
        (χ : (⟨op X.base, X.fiber⟩ : Z.Grothendieck) ⟶ J.obj E),
        (∃ e, i.hom.base = eqToHom e) → (∃ e, v.base = eqToHom e) →
        (∃ e, χ.base = eqToHom e) →
        coGrothReverse Z t ≫ χ ≫ J.map v = χ ≫ J.map (i.hom ≫ a ≫ i.inv ≫ v) →
        m ≫ d.hom = d.hom ≫ t := by
  intro b y L l A z a K J c hc hm E W i v χ hi hv hχ he
  obtain ⟨ev, hv⟩ := hv
  obtain ⟨ei, hi⟩ := hi
  haveI : IsIso (J.map v) := groth_isIso_of_vertical Z (J.map v) (congrArg K.obj ev) (by
    change K.map v.base = _
    rw [hv, eqToHom_map])
  refine coGrothReverse_intertwines Z t m l c d χ (J.mapIso i) (J.map v)
    hc hd hχ ⟨congrArg K.obj ei, ?_⟩ ht hm ?_
  · change K.map i.hom.base = _
    rw [hi, eqToHom_map]
  · have hl : coGrothReverse Z l = J.map a := coGrothReverse_trivialActionLabelIso P F Z q U g x
    rw [hl, he, J.map_comp, J.map_comp a, J.map_comp i.inv]
    rfl

end HodgeAtoms.Stack
