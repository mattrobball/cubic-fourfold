module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_action_label_categories
public import HodgeAtoms.Nodes.Concepts.scheme_action_section_restriction_arrow

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Unit-labelled restrictions of compatible points compose, with the final
point transported along the given identification of the composite equivariant map. -/
@[blueprint "scheme_action_section_restriction_composition"]
theorem schemeActionSectionRestrictionComposition {S : Scheme.{u}} (G : Grp (Over S))
    {Q R T : Mod (Over S) G.X} (u : Q ⟶ R) (v : R ⟶ T) {w : Q ⟶ T} (hw : w = u ≫ v)
    {U V W : Over S} (b : U ⟶ V) (c : V ⟶ W) (s : U ⟶ Q.X) (t : V ⟶ R.X) (p : W ⟶ T.X)
    (hm : b ≫ t = s ≫ u.hom) (hn : c ≫ p = t ≫ v.hom) :
    let hc : (b ≫ c) ≫ p = s ≫ w.hom := by
      rw [hw, Category.assoc, hn, ← Category.assoc, hm, Category.assoc]
      rfl
    let B := (yonedaGrp.obj G).singleObjSection.toFunctor
    let l : SchemeActionLabels G Q := ⟨B.obj (op U), ⟨⟨s⟩⟩⟩
    let L := schemeActionLabelCategories G
    let law := (congrArg L.map hw).trans (L.map_comp u v)
    let h := congrArg (fun a : L.obj Q ⟶ L.obj T => a.toFunctor.obj l) law.symm
    let δm := schemeActionSectionRestrictionArrow G u b s t hm
    let δn := schemeActionSectionRestrictionArrow G v c t p hn
    let δc := schemeActionSectionRestrictionArrow G w (b ≫ c) s p hc
    δn.val ≫ (schemeActionLabelsMap G v).map δm.val ≫ eqToHom h = δc.val := by
  intro hc B l L law h δm δn δc
  apply δc.property.2
  let π := Grothendieck.forget (schemeActionPoints G T.X ⋙ discreteCat.{u,u})
  change π.map (δn.val ≫ (schemeActionLabelsMap G v).map δm.val ≫ eqToHom h) = _
  rw [π.map_comp, π.map_comp, eqToHom_map]
  change δn.val.base ≫ δm.val.base ≫ eqToHom _ = _
  rw [δn.property.1, δm.property.1, eqToHom_refl, Category.comp_id, op_comp, B.map_comp]

end HodgeAtoms.Stack
