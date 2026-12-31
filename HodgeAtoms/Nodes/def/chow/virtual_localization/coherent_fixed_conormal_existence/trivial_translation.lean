module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The translation of an action and the comparison of a trivial action with the projection
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false

/-- The label of the translation at a point is the group component of the point. -/
theorem coherentActionTranslation_hasVerticalLabel {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S)) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    HasVerticalLabel (x := pointTotal (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) V z)
      (y := pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)) V z)
      V (sliceExtensionActionGroupPoint hG hS V z)
      ((coherentActionTranslation hG hS).hom.app ⟨V, z⟩) :=
  (hasVerticalLabel_iff _ _ _).mpr ⟨coherentActionTranslation_base hG hS V z, _,
    coherentActionTranslation_base hG hS V z, coherentActionTranslation_label hG hS V z⟩

/-- For a trivial action, the comparison of the projection with the action, followed by the
translation, is the identity after forgetting the label. -/
theorem labelledTotalForget_fixingArrow {S : Scheme.{u}} {G : Grp (Over S)}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
        (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
        (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)).IsStack
      (Scheme.fppfTopology.over S))
    (c : (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS) :
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor ⟶
          (StackOver.ofSlice _ hG hS).X.toSchPseudofunctor) ≅
      coherentActionSliceMorphism hG hS ⟨_, rfl⟩)
    (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩)
    (hc : HEq ((sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι (StackOver.ofSlice _ hG hS).X.toSchPseudofunctor V).map
            ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
          ((Grothendieck.forget (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
            MonCat.toCat)).toPseudofunctor.comp K)) z.snd.1.base).map
          ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
            ((Grothendieck.forget (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
              MonCat.toCat)).toPseudofunctor.comp K)).mapId
                ⟨op z.snd.1.base⟩).inv.toNatTrans.app z.snd.1.fiber))) :
    (labelledTotalForget (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map
        (fixingArrow (coherentActionTranslation hG hS) c V z) = 𝟙 _ := by
  obtain ⟨h₀, ht₀⟩ := coherentActionTranslation_app hG hS V z
  have hv := sliceExtensionTotalComparison_map_vertical _
    ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)
  have h := forget_unit_labelArrow (sliceExtensionActionGroupPoint hG hS V z) z.snd.1.fiber h₀
    ((c.hom.as.app ⟨op V⟩).toNatTrans.app z).1 ((heq_of_eq hv).symm.trans hc)
  exact (congrArg (labelledTotalForget _ K).map (congrArg (fun k => _ ≫ k) ht₀)).trans h

end HodgeAtoms
