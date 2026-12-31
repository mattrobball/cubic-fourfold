module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
public import HodgeAtoms.Nodes.Concepts.scheme_action_section_restriction_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Restriction between evaluations of a pointed quotient diagram uses the
actual map on the two equivariant maps even when the base map is arbitrary. -/
@[blueprint "pointed_quotient_evaluation_restriction"]
def pointedQuotientEvaluationRestriction {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x y : StackActionQuotientTotal G A} (m : x ⟶ y) {V W : Over S} (b : V ⟶ W) :
    let Q := (torsorTotalSpace G).obj x.base
    let R := (torsorTotalSpace G).obj y.base
    let u := (torsorTotalSpace G).map m.base
    let B := (yonedaGrp.obj G).singleObjSection.toFunctor
    ∀ (s : V ⟶ Q.X) (t : W ⟶ R.X) (hs : b ≫ t = s ≫ u.hom),
      let l : SchemeActionLabels G Q := ⟨B.obj (op V), ⟨⟨s⟩⟩⟩
      let k : SchemeActionLabels G R := ⟨B.obj (op W), ⟨⟨t⟩⟩⟩
      let a := (Functor.Fiber.fiberInclusion.map m.fiber).app l
      let δ := (schemeActionSectionRestrictionArrow G u b s t hs).val
      {f : y.fiber.val.obj k ⟶ x.fiber.val.obj l //
        f ≫ a = y.fiber.val.map δ ∧
        f.base = eqToHom (Functor.congr_obj y.fiber.property k) ≫ B.map b.op ≫
          eqToHom (Functor.congr_obj x.fiber.property l).symm ∧
        ∀ g : y.fiber.val.obj k ⟶ x.fiber.val.obj l,
          g ≫ a = y.fiber.val.map δ → g = f} := by
  intro Q R u B s t hs l k a δ
  letI : IsGroupoid (CoherentEquivariantMaps G A Q) := coherentEquivariantMapFibreGroupoid G A hF Q
  let incl : CoherentEquivariantMaps G A Q ⥤ _ := Functor.Fiber.fiberInclusion
  let j := (incl.mapIso (asIso m.fiber)).app l
  have triangle : (y.fiber.val.map δ ≫ j.inv) ≫ a = y.fiber.val.map δ := by
    change (_ ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, j.inv_hom_id, Category.comp_id]
  refine ⟨_, triangle, ?_, fun g hg => (cancel_mono j.hom).mp (hg.trans triangle.symm)⟩
  let π := Pseudofunctor.Grothendieck.forget A.action
  let L := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj π
  let labels := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u,u})
  let l' := (schemeActionLabelsMap G u).obj l
  have hx := Functor.congr_obj x.fiber.property l
  have hy := Functor.congr_obj y.fiber.property l'
  have ha : π.map a = eqToHom (hx.trans hy.symm) := by
    have lift : L.IsHomLift (𝟙 labels) m.fiber.val := m.fiber.property
    have w := NatTrans.congr_app (IsHomLift.fac' L (𝟙 labels) m.fiber.val) l
    change π.map a = _ at w
    simpa only [NatTrans.comp_app, NatTrans.id_app, eqToHom_app, Category.id_comp,
      eqToHom_trans] using w
  have hδ : π.map (y.fiber.val.map δ) = eqToHom (Functor.congr_obj y.fiber.property k) ≫
      B.map b.op ≫ eqToHom hy.symm := by
    have w := Functor.congr_hom y.fiber.property δ
    have hd : (Grothendieck.forget (schemeActionPoints G R.X ⋙ discreteCat.{u, u})).map δ =
        B.map b.op :=
      (schemeActionSectionRestrictionArrow G u b s t hs).property.1
    exact w.trans (by congr 1; congr 1)
  have : IsIso (π.map a) := π.map_isIso j.hom
  apply (cancel_mono (π.map a)).mp
  have baseTriangle := congrArg π.map triangle
  change π.map (y.fiber.val.map δ ≫ j.inv) ≫ π.map a = π.map (y.fiber.val.map δ) at baseTriangle
  refine baseTriangle.trans ?_
  rw [ha, hδ]
  simp only [Category.assoc, eqToHom_trans]

end HodgeAtoms.Stack
