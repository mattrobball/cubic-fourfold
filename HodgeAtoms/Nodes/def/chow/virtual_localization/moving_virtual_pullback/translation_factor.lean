module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.component_base
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.translation_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.label_factor

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Factor the labelled arrow after transporting the torsor map to the chosen representative. -/
theorem translation_factor_at_section
    {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val) (qMod G q))
    (x : qMod G q ⟶ qMod G q)
    (hx : torsorModHom G q (pointedTorsorTranslation G q s hs g) = x) :
    let B := trivialCoherentAction (yonedaGrp.obj G) F.val
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let o : SchemeActionLabels G (qMod G q) := ⟨b, ⟨⟨s⟩⟩⟩
    let t := trivialActionSectionTranslateMap G F.property.1 q s hs g V
    let e := congrArg (fun y => (coherentEquivariantMapsPrecomp G B y).obj V) hx
    let v := (t ≫ eqToHom e).val.app o
    ∀ (z : F.val.obj ⟨op U⟩) (i : V.val.obj o ≅ ⟨b, z⟩),
      (∃ h, i.hom.base = eqToHom h) →
      let y : B.action.Grothendieck := ⟨b, z⟩
      let l : y ⟶ y := ⟨⟨𝟙 (op U), g⟩, (F.val.mapId ⟨op U⟩).hom.toNatTrans.app z⟩
      ∃ a : o ⟶ (schemeActionLabelsMap G x).obj o,
        V.val.map a = i.hom ≫ l ≫ i.inv ≫ v := by
  subst x
  intro B b o t e v z i hi
  obtain ⟨h, hi⟩ := hi
  have hi' : i.inv.base = eqToHom h.symm := by
    have hc : i.hom.base ≫ i.inv.base = 𝟙 (V.val.obj o).base :=
      congrArg Pseudofunctor.Grothendieck.Hom.base i.hom_inv_id
    rw [hi] at hc
    exact (cancel_epi (eqToHom h)).mp (hc.trans (eqToHom_trans h h.symm).symm)
  obtain ⟨a, ha, he⟩ := trivialAction_label_of_translation G F q s hs g V
  refine ⟨a, ?_⟩
  have hv : v = t.val.app o := by
    change ((t ≫ 𝟙 _).val.app o) = _
    rw [Category.comp_id]
  rw [hv]
  refine trivialAction_factor_of_forget_eq (yonedaGrp.obj G) F.val U g z i _ _ ?_ he
  have hf := Functor.congr_hom V.property a
  have ht := coherentMaps_app_base G B (qMod G q) V _ t o
  rw [hi, hi', ht, eqToHom_trans]
  have hb : (Grothendieck.forget
      (schemeActionPoints G (qMod G q).X ⋙ discreteCat.{u,u})).map a =
      (⟨𝟙 (op U), g⟩ : b ⟶ b) := ha
  rw [hb] at hf
  exact hf

end HodgeAtoms.Stack
