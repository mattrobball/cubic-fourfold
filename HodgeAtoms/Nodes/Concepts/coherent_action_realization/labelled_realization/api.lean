module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.labelled_translate.api
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A transformation from the moved diagram to the point diagram in the labelled total
category realizes the coherent action when its components carry the given group labels. -/
theorem dmActionRealizesCoherentAction_of_labelledTrans
    {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
        MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (actStrict : StrictSliceGroupAction G ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B))
    (act : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice _ hG hS).X (StackOver.ofSlice _ hG hS).toBase)
    (hsmul : act.smul = sliceExtensionActionMorphism hG hS actStrict)
    (β : (Pseudofunctor.CoGrothendieck.map (sliceExtensionActionMorphism hG hS actStrict) ⋙
            sliceExtensionTotalComparison _) ⋙
            Stack.labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor ⟶
          (Pseudofunctor.CoGrothendieck.map
            (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
            sliceExtensionTotalComparison _) ⋙
            Stack.labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor)
    (hβ : ∀ z, (β.app z).base =
      eqToHom (HodgeAtoms.Stack.labelledTotalInclusion_obj_base B
          (yonedaGrp.obj G).singleObjSection.toFunctor
          ((Pseudofunctor.CoGrothendieck.map (sliceExtensionActionMorphism hG hS actStrict) ⋙
            sliceExtensionTotalComparison _).obj z)) ≫
        (Stack.singleObjSectionLabel (op z.fiber.snd.1.base)
          (sliceExtensionActionGroupPoint hG hS z.base z.fiber)).op ≫
        eqToHom (HodgeAtoms.Stack.labelledTotalInclusion_obj_base B
          (yonedaGrp.obj G).singleObjSection.toFunctor
          ((Pseudofunctor.CoGrothendieck.map
            (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) ⋙
            sliceExtensionTotalComparison _).obj z)).symm) :
    DmActionRealizesCoherentAction
      (X := ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B, hG, hS⟩)
      act ⟨B, rfl⟩ := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor
  let F := J.toPseudofunctor.comp B
  let A : CoherentGroupPresheafAction (yonedaGrp.obj G) F := ⟨B, rfl⟩
  refine (dmActionRealizesCoherentAction_iff (X := ⟨F, hG, hS⟩) act A).mpr ?_
  rw [hsmul]
  intro P proj total point moved over test labels forgetA
  have : ∀ b, IsGroupoid (B.obj b) := fun b => action_fiber_isGroupoid A hG b.as
  have hb : moved ⋙ over = test :=
    sliceExtensionAction_totalComparison_forget_eq hG hS actStrict
  obtain ⟨i₁, hi₁⟩ := coherentActionRecovery_iso A hG point test rfl
  obtain ⟨i₂, hi₂⟩ := coherentActionRecovery_iso A hG moved test hb
  have lift (V W : P.CoGrothendieck ⥤ F.CoGrothendieck)
      (τ : W ⋙ labelledTotalInclusion B J ⟶ V ⋙ labelledTotalInclusion B J) :
      ∃ t : coherentActionRecoveryFunctor A hG V ⟶ coherentActionRecoveryFunctor A hG W,
        ∀ z, (Pseudofunctor.Grothendieck.forget B).map (t.app (op z)) =
          (τ.app z).base.unop := by
    refine ⟨Stack.translateOfLabelledHom B J V W
      (Functor.whiskerRight τ (Stack.labelledTotalToGrothOpp B)), ?_⟩
    intro z
    rfl
  obtain ⟨t, ht⟩ := lift point moved β
  refine ⟨coherentActionRecoveryFunctor A hG point, ?_⟩
  refine ⟨coherentActionRecoveryFunctor A hG moved, ?_⟩
  refine ⟨coherentActionRecoveryForgetEq A hG point test rfl, ?_⟩
  refine ⟨coherentActionRecoveryForgetEq A hG moved test hb, ?_⟩
  refine ⟨i₁, i₂, t, hi₁, hi₂, ?_⟩
  intro z
  have hz := hβ z
  change (β.app z).base = 𝟙 _ ≫ _ ≫ 𝟙 _ at hz
  rw [Category.id_comp, Category.comp_id] at hz
  exact (Category.comp_id _).trans ((ht z).trans ((congrArg Quiver.Hom.unop hz).trans
    (Category.id_comp _).symm))

end HodgeAtoms
