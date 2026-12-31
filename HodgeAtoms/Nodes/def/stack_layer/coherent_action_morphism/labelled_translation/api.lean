module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp

/-!
# The action of a point as a translation of total categories

For a coherent action of a group scheme `G` on a stack `X`, the point `g` of `G` gives an arrow with
label `g` from `g · x` to `x` in the labelled total category. These arrows are natural in the point
`(g, x)` of the action product, also along restrictions of the test scheme.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open CategoryTheory.Pseudofunctor
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {B : LocallyDiscrete
    (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
  (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
    (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
  (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
    (Scheme.fppfTopology.over S))

/-- The object of the total category over the slice of `G` given by a point of the action
product. -/
private def actionPointObject (x : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck) :
    (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      B).CoGrothendieck :=
  ⟨Over.mk (Y := x.fiber.snd.1.base) (sliceExtensionActionGroupPoint hG hS x.base x.fiber),
    x.fiber.snd.1.fiber⟩

/-- The point object of a restricted point of the action product. -/
private def actionPointObjectPull {T : Scheme.{u}} (y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck) (g : T ⟶ y.base) :
    (((Over.forget G.X).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp
      B).CoGrothendieck :=
  actionPointObject hG hS ⟨T, ((groupSchemeActionProduct G.X
    (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.fiber⟩

private def actionPointArrowFst {x y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    actionPointObject hG hS x ⟶ actionPointObjectPull hG hS y f.base :=
  coherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor B G.X
      ((((groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS)).app ⟨op x.base⟩).toFunctor.map f.fiber)).1
      (sliceExtensionActionGroupPoint hG hS x.base x.fiber)
      (sliceExtensionActionGroupPoint hG hS x.base
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f.base.op.toLoc).toFunctor.obj y.fiber))
      (sliceExtensionActionGroupPoint_comp hG hS x.base f.fiber)

private def actionPointArrowSnd {x y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    actionPointObjectPull hG hS y f.base ⟶ actionPointObject hG hS y :=
  coherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor B G.X
      ((coherentActionProjectionLift G.X hG hS f.base.op.toLoc).val.app y.fiber)
      (sliceExtensionActionGroupPoint hG hS x.base
        (((groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.map
          f.base.op.toLoc).toFunctor.obj y.fiber))
      (sliceExtensionActionGroupPoint hG hS y.base y.fiber)
      (groupPoint_comp_of_lift (G := G) hG hS f.base.op.toLoc y.fiber _
        ((coherentActionProjectionLift G.X hG hS f.base.op.toLoc).property y.fiber))

/-- The arrow of the point objects given by an arrow of the action product. -/
private def actionPointArrow {x y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    actionPointObject hG hS x ⟶ actionPointObject hG hS y :=
  actionPointArrowFst hG hS f ≫ actionPointArrowSnd hG hS f

/-- The action on an arrow of the action product, in the total category. -/
private theorem total_map_action {x y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    (sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).map
      ((CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩)).map f) =
    (coherentActionPointFunctor G B).map (actionPointArrow hG hS f) := by
  have h₁ := coherentActionSliceApp_map_val hG hS (V := ⟨op x.base⟩) f.fiber
  have h₂ := coherentActionSliceNatIso_fac hG hS f.base.op.toLoc y.fiber
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => ((coherentActionSliceApp hG hS ⟨B, rfl⟩ ⟨op x.base⟩).map
    f.fiber).1 ≫ k) h₂).trans ?_
  exact (congrArg (fun k => k ≫ _) h₁).trans ((coherentActionPointFunctor G B).map_comp _ _).symm

/-- The inclusion over the slice of `G` sends the lift of an arrow to the image of the arrow. -/
private theorem inclusion_map_pointLift
    {w w' : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    (φ : w ⟶ w') (a : w.base ⟶ G.X) (b : w'.base ⟶ G.X) (h : φ.base ≫ b = a) :
    (labelledTotalInclusion B ((Over.forget G.X).op ⋙
      (yonedaGrp.obj G).singleObjSection.toFunctor)).map
        (coherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor B G.X φ a b h) =
      (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map φ := by
  rw [coherentPointLift_eq]
  rfl

/-- The projection on an arrow of the action product, in the total category. -/
private theorem total_map_projection_eq {x y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    (sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).map
      ((CoGrothendieck.map (groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS))).map f) =
    ((((groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS)).app ⟨op x.base⟩).toFunctor.map f.fiber)).1 ≫
      (coherentActionProjectionLift G.X hG hS f.base.op.toLoc).val.app y.fiber := by
  have h : ((groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS)).app ⟨op x.base⟩).toFunctor.map f.fiber ≫
      ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS)).naturality
        f.base.op.toLoc).hom.toNatTrans.app y.fiber =
      ((groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS)).app ⟨op x.base⟩).toFunctor.map f.fiber :=
    Category.comp_id _
  exact congrArg (fun k => k ≫
    (coherentActionProjectionLift G.X hG hS f.base.op.toLoc).val.app y.fiber)
    (congrArg (fun k => k.1) h)

private theorem total_map_projection {x y : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map
      ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).map
      ((CoGrothendieck.map (groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS))).map f)) =
    (labelledTotalInclusion B ((Over.forget G.X).op ⋙
      (yonedaGrp.obj G).singleObjSection.toFunctor)).map (actionPointArrow hG hS f) := by
  refine (congrArg _ (total_map_projection_eq hG hS f)).trans ?_
  refine ((labelledTotalInclusion B
    (yonedaGrp.obj G).singleObjSection.toFunctor).map_comp _ _).trans ?_
  have h := (labelledTotalInclusion B ((Over.forget G.X).op ⋙
    (yonedaGrp.obj G).singleObjSection.toFunctor)).map_comp (actionPointArrowFst hG hS f)
      (actionPointArrowSnd hG hS f)
  refine Eq.trans ?_ h.symm
  exact (congrArg₂ (fun k l => k ≫ l) (inclusion_map_pointLift _ _ _ _)
    (inclusion_map_pointLift _ _ _ _)).symm

/-- The point functor followed by the inclusion is the translation functor followed by the
inclusion. -/
private theorem inclusion_map_pointFunctor {a b : (((Over.forget G.X).op ⋙
      (yonedaGrp.obj G).singleObjSection.toFunctor).toPseudofunctor.comp B).CoGrothendieck}
    (h : a ⟶ b) :
    (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map
      ((coherentActionPointFunctor G B).map h) =
    (CoGrothendieck.map (B.mapNatTrans (coherentActionPointLabel G)) ⋙
      labelledTotalInclusion B ((Over.forget G.X).op ⋙
        (yonedaGrp.obj G).singleObjSection.toFunctor)).map h := by
  rfl

private theorem isIso_coherentActionPointLabel_app (y : (Over G.X)ᵒᵖ) :
    IsIso ((coherentActionPointLabel G).app y) :=
  isIso_singleObjSectionLabel (P := yonedaGrp.obj G) (op y.unop.left) y.unop.hom

/-- For a coherent action, the arrows with label `g` from `g · x` to `x` form a natural isomorphism
of functors from the total category of the action product to the labelled total category. -/
def coherentActionTranslation :
    (CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
      sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)) ⋙
      labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor ≅
    (CoGrothendieck.map (groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hG hS)) ⋙
      sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)) ⋙
      labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor :=
  NatIso.ofComponents
    (fun x => @asIso _ _ _ _ ((labelledTotalTranslation B (coherentActionPointLabel G)).app
      (actionPointObject hG hS x))
        (@isIso_labelledTotalTranslation_app _ _ _ _ B _ _ (coherentActionPointLabel G)
          (actionPointObject hG hS x) (isIso_coherentActionPointLabel_app _)))
    (fun {x y} f => by
      have hn := (labelledTotalTranslation B (coherentActionPointLabel G)).naturality
        (actionPointArrow hG hS f)
      have h₁ := (congrArg (labelledTotalInclusion B
        (yonedaGrp.obj G).singleObjSection.toFunctor).map (total_map_action hG hS f)).trans
          (inclusion_map_pointFunctor (actionPointArrow hG hS f))
      have h₂ := total_map_projection hG hS f
      exact (congrArg (fun k => k ≫ _) h₁).trans (hn.trans (congrArg (fun k => _ ≫ k) h₂.symm)))

/-- The underlying arrow of the base of the translation is the identity. -/
private theorem coherentActionTranslation_base_eq (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    labelledArrowBase ((coherentActionTranslation hG hS).hom.app ⟨V, z⟩) = 𝟙 z.snd.1.base :=
  rfl

private theorem coherentActionTranslation_label_eq (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    labelledArrowLabel ((coherentActionTranslation hG hS).hom.app ⟨V, z⟩) =
      sliceExtensionActionGroupPoint hG hS V z :=
  (yonedaGrp.obj G).singleObjFiber_def _

private theorem isHomLift_of_eq_id {C D : Type*} [Category* C] [Category* D] (p : C ⥤ D) {T : D}
    {a b : C} (f : a ⟶ b) (ha : p.obj a = T) (h : a = b) (hf : f = eqToHom h) :
    p.IsHomLift (𝟙 T) f := by
  subst h ha
  rw [hf, eqToHom_refl]
  exact CategoryTheory.IsHomLift.id rfl

private theorem map_one_label {b b' : Over S} (f : b ⟶ b') (h : b = b') (hf : f = eqToHom h)
    (g : (yonedaGrp.obj G).obj (op b')) (g' : (yonedaGrp.obj G).obj (op b)) (hg : HEq g' g) :
    g' = (yonedaGrp.obj G).map f.op g := by
  subst h
  rw [hf, eqToHom_refl]
  exact (eq_of_heq hg).trans (Category.id_comp g).symm

/-- The label of the translation at a point of the action product is the group component of the
point. -/
theorem coherentActionTranslation_label (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    labelledArrowLabel ((coherentActionTranslation hG hS).hom.app ⟨V, z⟩) =
      (yonedaGrp.obj G).map (labelledArrowBase ((coherentActionTranslation hG hS).hom.app
        ⟨V, z⟩)).op (sliceExtensionActionGroupPoint hG hS V z) :=
  map_one_label _ rfl (coherentActionTranslation_base_eq hG hS V z) _ _
    (heq_of_eq (coherentActionTranslation_label_eq hG hS V z))

/-- The action moves the point `(g, x)` to the translate of `x` by `g`, and the translation is the
arrow with label `g`. -/
theorem coherentActionTranslation_app (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    ∃ h : (CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
        sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨V, z⟩ =
      ⟨z.snd.1.base, (B.map (singleObjSectionLabel (op z.snd.1.base)
        (sliceExtensionActionGroupPoint hG hS V z)).toLoc).toFunctor.obj z.snd.1.fiber⟩,
      (coherentActionTranslation hG hS).hom.app ⟨V, z⟩ =
        (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map (eqToHom h) ≫
          labelArrow B (sliceExtensionActionGroupPoint hG hS V z) z.snd.1.fiber := by
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl]
  have hid := (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map_id
    ((CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
      sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj ⟨V, z⟩)
  exact (Category.id_comp
    (labelArrow B (sliceExtensionActionGroupPoint hG hS V z) z.snd.1.fiber)).symm.trans
      (congrArg (fun k => k ≫ labelArrow B (sliceExtensionActionGroupPoint hG hS V z)
        z.snd.1.fiber) hid.symm)

/-- The translation lies over the identity of the test scheme. -/
theorem coherentActionTranslation_base (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    (Over.forget S).IsHomLift (𝟙 V)
      (labelledArrowBase ((coherentActionTranslation hG hS).hom.app ⟨V, z⟩)) :=
  isHomLift_of_eq_id _ _ z.snd.2 rfl (coherentActionTranslation_base_eq hG hS V z)

end HodgeAtoms.Stack
