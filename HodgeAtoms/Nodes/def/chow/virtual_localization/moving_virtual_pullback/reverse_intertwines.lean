module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_injective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_central
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.central_label

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v w

/-- A central operation detected by a labelled loop agrees with any vertical comparison
to the same loop, even if the evaluation formula has a common trailing isomorphism. -/
theorem coGrothReverse_intertwines {C : Type*} [Category* C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w}) [∀ U, IsGroupoid (Z.obj U)]
    {X Y L : Z.CoGrothendieck} {E W : Z.Grothendieck}
    (t : X ⟶ X) (m : Y ⟶ Y) (l : L ⟶ L)
    (c : Y ≅ L) (d : Y ≅ X)
    (χ : (⟨op X.base, X.fiber⟩ : Z.Grothendieck) ⟶ E)
    (i : E ≅ ⟨op L.base, L.fiber⟩) (v : E ⟶ W) [Mono v]
    (hc : ∃ e, c.hom.base = eqToHom e) (hd : ∃ e, d.inv.base = eqToHom e)
    (hχ : ∃ e, χ.base = eqToHom e) (hi : ∃ e, i.hom.base = eqToHom e)
    (ht : ∀ a : X ⟶ X, a.base = 𝟙 _ → t ≫ a = a ≫ t)
    (hm : c.inv ≫ m ≫ c.hom = l)
    (he : coGrothReverse Z t ≫ χ ≫ v =
      χ ≫ i.hom ≫ coGrothReverse Z l ≫ i.inv ≫ v) :
    m ≫ d.hom = d.hom ≫ t := by
  let rev {a b : Z.CoGrothendieck} (e : a ≅ b) :
      (⟨op a.base, a.fiber⟩ : Z.Grothendieck) ≅ ⟨op b.base, b.fiber⟩ :=
    ⟨coGrothReverse Z e.inv, coGrothReverse Z e.hom,
      by rw [← coGrothReverse_comp, e.hom_inv_id, coGrothReverse_id],
      by rw [← coGrothReverse_comp, e.inv_hom_id, coGrothReverse_id]⟩
  obtain ⟨eχ, hχ⟩ := hχ
  haveI : IsIso χ := groth_isIso_of_vertical Z χ eχ hχ
  have hm' : coGrothReverse Z m ≫ (rev c).hom = (rev c).hom ≫ coGrothReverse Z l := by
    change coGrothReverse Z m ≫ coGrothReverse Z c.inv = coGrothReverse Z c.inv ≫ _
    rw [← coGrothReverse_comp, ← coGrothReverse_comp, ← hm, Category.assoc,
      Category.assoc, c.hom_inv_id, Category.comp_id]
  have hcomm : coGrothReverse Z t ≫ (χ ≫ i.hom ≫ (rev c).inv ≫ (rev d).hom) =
      (χ ≫ i.hom ≫ (rev c).inv ≫ (rev d).hom) ≫ coGrothReverse Z t := by
    apply coGrothReverse_comm_vertical Z t ht
    obtain ⟨ec, hc⟩ := hc
    obtain ⟨ed, hd⟩ := hd
    obtain ⟨ei, hi⟩ := hi
    change χ.base ≫ i.hom.base ≫ (coGrothReverse Z c.hom).base ≫
      (coGrothReverse Z d.inv).base = _
    simp only [coGrothReverse_eq, hc, hd, hχ, hi, eqToHom_op, eqToHom_trans, eqToHom_refl]
  have h := central_comparison_intertwines (coGrothReverse Z t) (coGrothReverse Z m)
    (coGrothReverse Z l) (asIso χ) i (rev c) (rev d).symm v he hm' hcomm
  apply coGrothReverse_injective Z
  rw [coGrothReverse_comp, coGrothReverse_comp]
  exact h.symm

end HodgeAtoms.Stack
