module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_points
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.action_point_labels

/-!
# The square of a quotient map with the projection and the action
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "Lab(" G ")" => Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Drop(" G ")" => (Grothendieck.forget
  (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
local notation "Pt(" G ", " U ")" =>
  (LocallyDiscrete.mk ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)))

/-- Let `t` be a quotient map of a stack with an action of `G`, given by a transformation `q` to a stack
without labels. If the arrows between the images of two points are given by exactly one pair of a point
of `G` and an arrow to the translate, then the square of `t` with the projection and the action is
2-Cartesian for the cell given by the labels. -/
theorem IsQuotientLabelCell.isTwoCartesianWithCell {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete Lab(G) ⥤ᵖ Cat.{u, u + 1}} {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGB : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp B).obj ⟨U⟩))
    (hSB : (One(G).comp B).IsStack (Scheme.fppfTopology.over S))
    (hGK : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K)).obj ⟨U⟩))
    (hSK : (One(G).comp (Drop(G).comp K)).IsStack (Scheme.fppfTopology.over S))
    (q : B ⟶ Drop(G).comp K)
    (t : sliceExtension (One(G).comp B) ⟶ sliceExtension (One(G).comp (Drop(G).comp K)))
    (e : CoGrothendieck.map t ⋙ sliceExtensionTotalComparison (One(G).comp (Drop(G).comp K)) ≅
      sliceExtensionTotalComparison (One(G).comp B) ⋙ CoGrothendieck.map (One(G).whiskerLeft q))
    (v : ∀ z : (sliceExtension (One(G).comp B)).CoGrothendieck,
      (CoGrothendieck.forget (One(G).comp (Drop(G).comp K))).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison (One(G).comp B)).obj z).base) (e.hom.app z))
    (m : groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB) ≫ t ≅
      coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩ ≫ t)
    (hm : IsQuotientLabelCell q e (coherentActionTranslation hGB hSB) m)
    (bij : ∀ (U : Over S) (x y : B.obj Pt(G, U)), Function.Bijective
      (fun v : Σ g : (yonedaGrp.obj G).obj (op U),
          x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
        (show (q.app Pt(G, U)).toFunctor.obj x ⟶ (q.app Pt(G, U)).toFunctor.obj y from
          (q.app Pt(G, U)).toFunctor.map v.2 ≫
            (q.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
              (K.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app Pt(G, U)).toFunctor.obj y)))) :
    IsTwoCartesianWithCell (F := (StackOver.ofSlice _ hGB hSB).X) (X := (StackOver.ofSlice _ hGK hSK).X)
      (X' := (StackOver.ofSlice _ hGB hSB).X) (F' := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X) t t
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB))
      (coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩) m := by
  have hQ := (StackOver.ofSlice _ hGK hSK).X.isGroupoid
  have key := fun V : Scheme.{u} =>
    hm.exists_points q e v bij (coherentActionTranslation hGB hSB) m V
      (fun z => (hQ V).all_isIso _) (fun z => coherentActionTranslation_base hGB hSB V z)
      (exists_translation_comp_eq_map hGB hSB V) (exists_action_point_hom_of_translation hGB hSB V)
  refine isTwoCartesianWithCell_iff_points.mpr
    ⟨?_, fun V => (key V.as.unop).1, fun V => (key V.as.unop).2⟩
  intro V x y f g hf _
  exact CategoricalPullback.Hom.ext (show f.fst = g.fst from Discrete.hom_eq) hf

end HodgeAtoms.Stack
