module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.Tactic.CategoryTheory.Reassoc

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Shared pasting identity for relative DM cotangent level coherence: for arbitrary
scheme pseudofunctors with discrete-fibred intermediate `A2`, given the four-cell equality
with `ρA` kept opaque, expanding the first leg through the single comparison
`eF : pH ≅ l ≫ sH` and applying `ρC` left-whiskered by `l` equals `ρA`
followed by the expanded second leg through the single comparison `eS : d'H ≅ l ≫ tH`
and the associator. -/
@[blueprint "relative_dm_cotangent_level_coherent_pasting"]
theorem relativeDmCotangent_levelCoherent_pasting
    {S V' X A0 A1 A2 A3 A4 B0 : SchPseudofunctor.{u}}
    (β : A0 ⟶ B0) (g : B0 ⟶ X) (f : X ⟶ S)
    (pH : A0 ⟶ A1) (αa : A1 ⟶ X) (l : A0 ⟶ A3) (sH : A3 ⟶ A1) (tH : A3 ⟶ A4)
    (dh : A1 ⟶ A2) (qq : A4 ⟶ A2) (d'H : A0 ⟶ A4)
    (πm : A2 ⟶ S) (π' : A4 ⟶ V') (vv : V' ⟶ S)
    (cellP : (pH ≫ αa) ≅ (β ≫ g)) (cellA : (dh ≫ πm) ≅ (αa ≫ f))
    (cellQ : (qq ≫ πm) ≅ (π' ≫ vv))
    (hpd : (sH ≫ dh) ≅ (tH ≫ qq)) (δ : (pH ≫ dh) ⟶ (d'H ≫ qq))
    (eF : pH ≅ (l ≫ sH)) (eS : d'H ≅ (l ≫ tH))
    (ρA : ((β ≫ g) ≫ f) ≅ (d'H ≫ (π' ≫ vv)))
    (ρC : ((sH ≫ αa) ≫ f) ≅ (tH ≫ (π' ≫ vv)))
    (hFour : cellP.inv ▷ f ≫ (α_ pH αa f).hom ≫ pH ◁ cellA.inv ≫
        (α_ pH dh πm).inv ≫ δ ▷ πm ≫ (α_ d'H qq πm).hom ≫ d'H ◁ cellQ.hom = ρA.hom)
    (hρC : ρC.hom = (α_ sH αa f).hom ≫ sH ◁ cellA.inv ≫ (α_ sH dh πm).inv ≫
        hpd.hom ▷ πm ≫ (α_ tH qq πm).hom ≫ tH ◁ cellQ.hom)
    (hA₂ : ∀ T, IsDiscrete (A2.obj T)) :
    (cellP.inv ≫ (eF.hom ▷ αa) ≫ (α_ l sH αa).hom) ▷ f ≫
        (α_ l (sH ≫ αa) f).hom ≫ l ◁ ρC.hom =
      ρA.hom ≫ eS.hom ▷ (π' ≫ vv) ≫ (α_ l tH (π' ≫ vv)).hom := by
  rw [hρC]
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  have hPent := Bicategory.pentagon l sH αa f
  rw [reassoc_of% hPent]
  have hNatL := Bicategory.associator_naturality_left eF.hom αa f
  rw [reassoc_of% hNatL]
  have hNatR := Bicategory.associator_naturality_right l sH cellA.inv
  rw [← reassoc_of% hNatR]
  have hEx := Bicategory.whisker_exchange eF.hom cellA.inv
  rw [← reassoc_of% hEx]
  have hPentD := Bicategory.pentagon_inv_hom_hom_hom_inv l sH dh πm
  rw [← reassoc_of% hPentD]
  have hInvL := Bicategory.associator_inv_naturality_left eF.hom dh πm
  rw [reassoc_of% hInvL]
  have hMid := Bicategory.associator_naturality_middle l hpd.hom πm
  rw [← reassoc_of% hMid]
  have hPentQ := Bicategory.pentagon_inv_hom_hom_hom_hom l tH qq πm
  rw [← reassoc_of% hPentQ]
  have hNatQ := Bicategory.associator_naturality_right l tH cellQ.hom
  rw [← hNatQ]
  have hslide : (eF.hom ▷ dh) ▷ πm ≫ (α_ l sH dh).hom ▷ πm ≫ (l ◁ hpd.hom) ▷ πm ≫
        (α_ l tH qq).inv ▷ πm ≫ (α_ (l ≫ tH) qq πm).hom ≫ (l ≫ tH) ◁ cellQ.hom ≫
        (α_ l tH (π' ≫ vv)).hom =
      δ ▷ πm ≫ (α_ d'H qq πm).hom ≫ d'H ◁ cellQ.hom ≫ eS.hom ▷ (π' ≫ vv) ≫
        (α_ l tH (π' ≫ vv)).hom := by
    rw [← Bicategory.comp_whiskerRight_assoc, ← Bicategory.comp_whiskerRight_assoc,
      ← Bicategory.comp_whiskerRight_assoc]
    have htrans : (((eF.hom ▷ dh ≫ (α_ l sH dh).hom) ≫ (l ◁ hpd.hom)) ≫ (α_ l tH qq).inv) =
        δ ≫ eS.hom ▷ qq := by
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro b
      haveI := hA₂ b
      ext x
      exact Subsingleton.elim _ _
    rw [htrans, Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.associator_naturality_left_assoc eS.hom qq πm
        ((l ≫ tH) ◁ cellQ.hom ≫ (α_ l tH (π' ≫ vv)).hom),
      ← Bicategory.whisker_exchange_assoc eS.hom cellQ.hom (α_ l tH (π' ≫ vv)).hom]
  rw [hslide, reassoc_of% hFour]

end HodgeAtoms.Stack
