module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
import HodgeAtoms.Nodes.Concepts.scheme_action_label_categories
import HodgeAtoms.Nodes.Concepts.strict_cat_functor_pseudofunctor_constraints

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The constructed restriction for the identity quotient arrow and identity
test map is the identity of the evaluated section. -/
@[blueprint "pointed_quotient_evaluation_restriction_identity"]
theorem pointedQuotientEvaluationRestrictionIdentity {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (x : StackActionQuotientTotal G A) {V : Over S}
    (s : V ⟶ ((torsorTotalSpace G).obj x.base).X) :
    let u := (torsorTotalSpace G).map (𝟙 x.base)
    let hs : 𝟙 V ≫ s = s ≫ u.hom := by
      have hu : u = 𝟙 _ := (torsorTotalSpace G).map_id _
      rw [hu, Category.id_comp]; exact (Category.comp_id s).symm
    (pointedQuotientEvaluationRestriction G A hF (𝟙 x) (𝟙 V) s s hs).val = 𝟙 _ := by
  intro u hs
  let Q := (torsorTotalSpace G).obj x.base
  let B := (yonedaGrp.obj G).singleObjSection.toFunctor
  let l : SchemeActionLabels G Q := ⟨B.obj (op V), ⟨⟨s⟩⟩⟩
  let δ := schemeActionSectionRestrictionArrow G u (𝟙 V) s s hs
  have hu : u = 𝟙 Q := (torsorTotalSpace G).map_id _
  have hl : (schemeActionLabelsMap G u).obj l = l := by
    rw [hu]
    exact congrArg (fun m => (Cat.Hom.toFunctor m).obj l) ((schemeActionLabelCategories G).map_id Q)
  have hδ : δ.val = eqToHom hl.symm := by
    refine (δ.property.2 _ ?_).symm
    change (Grothendieck.forget _).map (eqToHom hl.symm) = B.map (𝟙 V).op
    rw [eqToHom_map, op_id, B.map_id]
    rfl
  have hf : (Functor.Fiber.fiberInclusion.map (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 x : x ⟶ x))).app l =
      eqToHom (congrArg x.fiber.val.obj hl.symm) := by
    let J := (torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A
    let P := J.toPseudofunctor.comp (𝟭 Cat.{u+1,u+1}).toPseudofunctor'
    let inc : CoherentEquivariantMaps G A Q ⥤ _ := Functor.Fiber.fiberInclusion
    change (inc.map ((P.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber)).app l = _
    rw [(strictCatFunctorPseudofunctorConstraints J).1 (op x.base)]
    simp only [eqToIso.inv, Cat.eqToHom_app, eqToHom_map, eqToHom_app]
  apply ((pointedQuotientEvaluationRestriction G A hF (𝟙 x) (𝟙 V) s s hs).property.2.2 (𝟙 _) ?_).symm
  change 𝟙 _ ≫ (Functor.Fiber.fiberInclusion.map (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 x : x ⟶ x))).app l = x.fiber.val.map δ.val
  rw [Category.id_comp, hf, hδ, eqToHom_map]

end HodgeAtoms.Stack
