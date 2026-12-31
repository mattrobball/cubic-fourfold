module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public import HodgeAtoms.Nodes.Concepts.scheme_action_section_diagram

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The unit-labelled restriction from a target section to the image of a
compatible source section over a map of tests. The base determines the
arrow in the category of labelled points. -/
@[blueprint "scheme_action_section_restriction_arrow"]
def schemeActionSectionRestrictionArrow {S : Scheme.{u}} (G : Grp (Over S))
    {Q R : Mod (Over S) G.X} (m : Q ⟶ R) {V W : Over S} (b : V ⟶ W)
    (s : V ⟶ Q.X) (t : W ⟶ R.X) (h : b ≫ t = s ≫ m.hom) :
    let B := (yonedaGrp.obj G).singleObjSection.toFunctor
    let x : SchemeActionLabels G Q := ⟨B.obj (op V), ⟨⟨s⟩⟩⟩
    let y : SchemeActionLabels G R := ⟨B.obj (op W), ⟨⟨t⟩⟩⟩
    {f : y ⟶ (schemeActionLabelsMap G m).obj x //
      f.base = B.map b.op ∧ ∀ g : y ⟶ (schemeActionLabelsMap G m).obj x,
        g.base = B.map b.op → g = f} := by
  intro B x y
  let φ : op (Over.mk (𝟙 W)) ⟶ op (Over.mk b) :=
    op (Over.homMk b (Category.comp_id b))
  let hsrc : y = (schemeActionSectionDiagram G R t).obj (op (Over.mk (𝟙 W))) := by
    change (⟨B.obj (op W), ⟨⟨t⟩⟩⟩ : SchemeActionLabels G R) =
      ⟨B.obj (op W), ⟨⟨𝟙 W ≫ t⟩⟩⟩
    rw [Category.id_comp]
  let htgt : (schemeActionSectionDiagram G R t).obj (op (Over.mk b)) =
      (schemeActionLabelsMap G m).obj x := by
    change (⟨B.obj (op V), ⟨⟨b ≫ t⟩⟩⟩ : SchemeActionLabels G R) =
      ⟨B.obj (op V), ⟨⟨s ≫ m.hom⟩⟩⟩
    rw [h]
  let f : y ⟶ (schemeActionLabelsMap G m).obj x :=
    eqToHom hsrc ≫ (schemeActionSectionDiagram G R t).map φ ≫ eqToHom htgt
  have hfbase : f.base = B.map b.op := by
    change (Grothendieck.forget _).map f = B.map b.op
    rw [show f = eqToHom hsrc ≫ (schemeActionSectionDiagram G R t).map φ ≫ eqToHom htgt from rfl,
      Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change eqToHom _ ≫ ((schemeActionSectionDiagram G R t).map φ).base ≫ eqToHom _ =
      B.map b.op
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact ⟨f, hfbase, fun g hg => Grothendieck.ext g f (hg.trans hfbase.symm) Discrete.hom_eq⟩

end HodgeAtoms.Stack
