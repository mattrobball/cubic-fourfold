module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_exists
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.whisker.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_label_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.square_cell_compat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_trivial

/-!
# The cells of the quotient squares of a map from a stack with trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

local notation "Lab(" G ")" => Grothendieck (Functor.comp.{_, _, _, _, _, _ + 1} (yonedaGrp.obj G)
  (Functor.comp.{_, _, _, _, _, _ + 1} (forget₂ GrpCat MonCat) MonCat.toCat))
local notation "Drop(" G ")" => (Grothendieck.forget
  (Functor.comp.{_, _, _, _, _, _ + 1} (yonedaGrp.obj G)
  (Functor.comp.{_, _, _, _, _, _ + 1} (forget₂ GrpCat MonCat) MonCat.toCat))).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
local notation "Cmp(" G ", " α "; " i ")" =>
  CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map (One(G).whiskerLeft α)
local notation "Vert(" e ")" => ∀ z, (CoGrothendieck.forget _).IsHomLift
  (𝟙 ((sliceExtensionTotalComparison _).obj z).base) ((e).hom.app z)
local notation "Pt(" G ", " U ")" =>
  (LocallyDiscrete.mk ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Drp(" P ", " K ")" => (Grothendieck.forget
  (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
local notation "Ext(" P ", " B ")" =>
  sliceExtension ((P).singleObjSection.toFunctor.toPseudofunctor.comp B)
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "F(" a ", " V "; " y ")" => (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.obj y
local notation "Mp(" a ", " V "; " k ")" => (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.map k
local notation "Cp(" m ", " V "; " z ")" => ((m).hom.as.app ⟨op V⟩).toNatTrans.app z

variable {S : Scheme.{u}} {G : Grp (Over S)}

seal sliceExtension sliceExtensionTotalComparison in
/-- Let `α` be an equivariant map over `i`, let `q` and `q'` be transformations to stacks without labels,
giving maps `t` and `t'`, and let `d` be a map, giving `f`, with `q ≫ d ≅ α ≫ q'`. There are a cell `κ`
from `t ≫ f` to `i ≫ t'` and a cell of `t'` with the projection and the action, for which this square is
2-Cartesian, such that in each fibre `κ` carries every cell of `t` given by the labels, and the
equivariance cell of `α`, to it. -/
theorem exists_quotientLabelSquareCells
    {K₀ K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {B : LocallyDiscrete Lab(G) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K₀)).obj ⟨U⟩))
    (hSF : (One(G).comp (Drop(G).comp K₀)).IsStack (Scheme.fppfTopology.over S))
    (hGB : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp B).obj ⟨U⟩))
    (hSB : (One(G).comp B).IsStack (Scheme.fppfTopology.over S))
    (hGK : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K)).obj ⟨U⟩))
    (hSK : (One(G).comp (Drop(G).comp K)).IsStack (Scheme.fppfTopology.over S))
    (hGK' : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K')).obj ⟨U⟩))
    (hSK' : (One(G).comp (Drop(G).comp K')).IsStack (Scheme.fppfTopology.over S))
    (α : Drop(G).comp K₀ ⟶ B) (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGB hSB))
    (eᵢ : Cmp(G, α; i.left)) (vᵢ : Vert(eᵢ))
    (q : Drop(G).comp K₀ ⟶ Drop(G).comp K)
    (t : StackInGroupoids.Hom (StackOver.ofSlice _ hGF hSF).X (StackOver.ofSlice _ hGK hSK).X)
    (e : Cmp(G, q; t)) (v : Vert(e))
    (q' : B ⟶ Drop(G).comp K')
    (t' : StackInGroupoids.Hom (StackOver.ofSlice _ hGB hSB).X (StackOver.ofSlice _ hGK' hSK').X)
    (e' : Cmp(G, q'; t')) (v' : Vert(e'))
    (d : K ⟶ K')
    (f : StackInGroupoids.Hom (StackOver.ofSlice _ hGK hSK).X (StackOver.ofSlice _ hGK' hSK').X)
    (eᵩ : Cmp(G, Drop(G).whiskerLeft d; f)) (vᵩ : Vert(eᵩ))
    (θ : q ≫ Drop(G).whiskerLeft d ≅ α ≫ q')
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGB hSB).X; coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩ ≫ i.left,
      (groupSchemeActionProductMap G.X i).left ≫ coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGB hSB α i eᵢ (coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩) (coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩) cell V z)
    (bij : ∀ (U : Over S) (x y : B.obj Pt(G, U)), Function.Bijective
      (fun v : Σ g : (yonedaGrp.obj G).obj (op U),
          x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
        (show (q'.app Pt(G, U)).toFunctor.obj x ⟶ (q'.app Pt(G, U)).toFunctor.obj y from
          (q'.app Pt(G, U)).toFunctor.map v.2 ≫
            (q'.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
              (K'.mapId ⟨op U⟩).hom.toNatTrans.app ((q'.app Pt(G, U)).toFunctor.obj y)))) :
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (StackOver.ofSlice _ hGF hSF).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)
    let pr' : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X
        (StackOver.ofSlice _ hGB hSB).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)
    let j : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X := (groupSchemeActionProductMap G.X i).left
    let act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (StackOver.ofSlice _ hGF hSF).X := coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩
    let act' : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X
        (StackOver.ofSlice _ hGB hSB).X := coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩
    ∃ (κ : Cell((StackOver.ofSlice _ hGF hSF).X, (StackOver.ofSlice _ hGK' hSK').X; t ≫ f, i.left ≫ t'))
      (m : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X,
          (StackOver.ofSlice _ hGK' hSK').X; pr' ≫ t', act' ≫ t')),
      IsTwoCartesianWithCell t' t' pr' act' m ∧
      ∀ (l : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
          (StackOver.ofSlice _ hGK hSK).X; pr ≫ t, act ≫ t))
        (_ : IsQuotientLabelCell q e (coherentActionTranslation hGF hSF) l) (V : Scheme.{u})
        (z : (groupSchemeActionProduct G.X
          (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
        Mp(f, V; show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(l, V; z)) ≫
          (show F(f, V; F(t, V; F(act, V; z))) ⟶ F(t', V; F(i.left, V; F(act, V; z))) from
            Cp(κ, V; F(act, V; z))) ≫
          Mp(t', V; show F(i.left, V; F(act, V; z)) ⟶ F(act', V; F(j, V; z)) from Cp(cell, V; z)) =
        (show F(f, V; F(t, V; F(pr, V; z))) ⟶ F(t', V; F(i.left, V; F(pr, V; z))) from
            Cp(κ, V; F(pr, V; z))) ≫
          Mp(t', V; show F(i.left, V; F(pr, V; z)) ⟶ F(pr', V; F(j, V; z)) from
            Cp(productMapSndCell hGF hSF hGB hSB i, V; z)) ≫
          (show F(t', V; F(pr', V; F(j, V; z))) ⟶ F(t', V; F(act', V; F(j, V; z))) from
            Cp(m, V; F(j, V; z))) := by
  intro pr pr' j act act'
  exact (exists_cell_fibre_compat α (i := i.left) eᵢ vᵢ q (t := t) e v q' (t' := t') e' v'
    (Drop(G).whiskerLeft d) (f := f) eᵩ vᵩ θ
    (fun _ _ ψ h => labelledTotalForget_labelledArrowMap_eq_id d ψ h)
    (productMapSndCell hGF hSF hGB hSB i) (coherentActionTranslation hGF hSF)
    (coherentActionTranslation hGB hSB) cell
    (fun V z => (componentsAt_iff hGF hSF hGB hSB α i eᵢ vᵢ cell V z).mp (hcell V z))).elim fun κ compat =>
      (exists_isQuotientLabelCell q' (t := t') e' (coherentActionTranslation hGB hSB) v'
        (coherentActionTranslation_base hGB hSB)).elim fun m hm =>
          ⟨κ, m, hm.isTwoCartesianWithCell hGB hSB hGK' hSK' q' t' e' v' m bij, compat m hm⟩

/-- The cell of `t` with the projection given by the labels, followed by an identification `u` of the
projection with the action whose fixing arrows have no label, is the label cell of `t`. -/
theorem isQuotientLabelCell_of_labelIso {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
    {K₀ K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : Drp(P, K₀) ⟶ Drp(P, K)) {t : Ext(P, Drp(P, K₀)) ⟶ Ext(P, Drp(P, K))}
    (e : CoGrothendieck.map t ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map
        ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q))
    (vertical : ∀ z, (CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, Drp(P, K₀))}
    (tr : totalAfter Inc(P, Drp(P, K₀)) act ≅ totalAfter Inc(P, Drp(P, K₀)) pr)
    (u : pr ≅ act) (w₀ : pr ≫ t ≅ pr ≫ t)
    (g : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal pr V z).base))
    (hg : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal act V z) (y := pointTotal pr V z)
      V (g V z) (tr.hom.app ⟨V, z⟩))
    (hu : ∀ (V : C) (z : W.obj ⟨op V⟩)
        (ω : (sliceExtensionTotalComparison _).obj ⟨V, F(pr, V; z)⟩ ⟶
          (sliceExtensionTotalComparison _).obj ⟨V, F(act, V; z)⟩)
        (_ : (sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι Ext(P, Drp(P, K₀)) V).map Cp(u, V; z)) = ω),
      (labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K₀).map
        (Inc(P, Drp(P, K₀)).map ω ≫ tr.hom.app ⟨V, z⟩) = 𝟙 _)
    (hw : ∀ (V : C) (z : W.obj ⟨op V⟩)
        (ω : (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F(pr, V; z))⟩ ⟶
          (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F(pr, V; z))⟩)
        (_ : (sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι Ext(P, Drp(P, K)) V).map Cp(w₀, V; z)) = ω),
      HEq (e.inv.app ⟨V, F(pr, V; z)⟩ ≫ ω ≫ e.hom.app ⟨V, F(pr, V; z)⟩).fiber
        ((trivialActionLabelIso P K₀ K q (pointTotal pr V z).base (g V z) (pointTotal pr V z).fiber).inv ≫
          (K.mapId ⟨op (pointTotal pr V z).base⟩).inv.toNatTrans.app _)) :
    IsQuotientLabelCell q e tr (w₀ ≪≫ Bicategory.whiskerRightIso
      (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) u t) :=
  (isQuotientLabelCell_iff q e tr _).mpr fun V z => quotientLabelCell_of_labelIso q e vertical tr u w₀ V z (g V z) (hg V z)
    (hu V z _ (sliceExtensionTotalComparison_map_vertical _ _))
    (hw V z _ (sliceExtensionTotalComparison_map_vertical _ _))

seal sliceExtension sliceExtensionTotalComparison in
/-- `exists_quotientSquareCells` with the conditions on the cells of the source stated as identities of
labelled arrows. -/
theorem exists_quotientSquareCells_of_labels
    {K₀ K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {B : LocallyDiscrete Lab(G) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K₀)).obj ⟨U⟩))
    (hSF : (One(G).comp (Drop(G).comp K₀)).IsStack (Scheme.fppfTopology.over S))
    (hGB : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp B).obj ⟨U⟩))
    (hSB : (One(G).comp B).IsStack (Scheme.fppfTopology.over S))
    (hGK : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K)).obj ⟨U⟩))
    (hSK : (One(G).comp (Drop(G).comp K)).IsStack (Scheme.fppfTopology.over S))
    (hGK' : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K')).obj ⟨U⟩))
    (hSK' : (One(G).comp (Drop(G).comp K')).IsStack (Scheme.fppfTopology.over S))
    (α : Drop(G).comp K₀ ⟶ B) (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGB hSB))
    (eᵢ : Cmp(G, α; i.left)) (vᵢ : Vert(eᵢ))
    (q : Drop(G).comp K₀ ⟶ Drop(G).comp K)
    (t : StackInGroupoids.Hom (StackOver.ofSlice _ hGF hSF).X (StackOver.ofSlice _ hGK hSK).X)
    (e : Cmp(G, q; t)) (v : Vert(e))
    (q' : B ⟶ Drop(G).comp K')
    (t' : StackInGroupoids.Hom (StackOver.ofSlice _ hGB hSB).X (StackOver.ofSlice _ hGK' hSK').X)
    (e' : Cmp(G, q'; t')) (v' : Vert(e'))
    (d : K ⟶ K')
    (f : StackInGroupoids.Hom (StackOver.ofSlice _ hGK hSK).X (StackOver.ofSlice _ hGK' hSK').X)
    (eᵩ : Cmp(G, Drop(G).whiskerLeft d; f)) (vᵩ : Vert(eᵩ))
    (θ : q ≫ Drop(G).whiskerLeft d ≅ α ≫ q')
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X, (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF), coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩))
    (g : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj G).obj (op (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V z).base))
    (hg : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      HasVerticalLabel (x := pointTotal (coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩) V z) (y := pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V z) V (g V z)
        ((coherentActionTranslation hGF hSF).hom.app ⟨V, z⟩))
    (hu : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩)
        (ω : (sliceExtensionTotalComparison _).obj ⟨V, F((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)), V; z)⟩ ⟶
          (sliceExtensionTotalComparison _).obj ⟨V, F((coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩), V; z)⟩)
        (_ : (sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor V).map Cp(c, V; z)) = ω),
      (labelledTotalForget (Grothendieck.forget (Functor.comp.{_, _, _, _, _, _ + 1} (yonedaGrp.obj G) (Functor.comp.{_, _, _, _, _, _ + 1} (forget₂ GrpCat MonCat) MonCat.toCat))) K₀).map
        ((labelledTotalInclusion _ (yonedaGrp.obj G).singleObjSection.toFunctor).map ω ≫
          (coherentActionTranslation hGF hSF).hom.app ⟨V, z⟩) = 𝟙 _)
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGB hSB).X; coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩ ≫ i.left,
      (groupSchemeActionProductMap G.X i).left ≫ coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGB hSB α i eᵢ (coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩) (coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩) cell V z)
    (w₀ : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X, (StackOver.ofSlice _ hGK hSK).X;
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) t,
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) t))
    (hw : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩)
        (ω : (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)), V; z))⟩ ⟶
          (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; F((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)), V; z))⟩)
        (_ : (sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGK hSK).X.toSchPseudofunctor V).map Cp(w₀, V; z)) = ω),
      HEq (e.inv.app ⟨V, F((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)), V; z)⟩ ≫ ω ≫ e.hom.app ⟨V, F((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)), V; z)⟩).fiber
        ((trivialActionLabelIso (yonedaGrp.obj G) K₀ K q (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V z).base
            (g V z) (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V z).fiber).inv ≫
          (K.mapId ⟨op (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V z).base⟩).inv.toNatTrans.app _))
    (bij : ∀ (U : Over S) (x y : B.obj Pt(G, U)), Function.Bijective
      (fun v : Σ g : (yonedaGrp.obj G).obj (op U),
          x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
        (show (q'.app Pt(G, U)).toFunctor.obj x ⟶ (q'.app Pt(G, U)).toFunctor.obj y from
          (q'.app Pt(G, U)).toFunctor.map v.2 ≫
            (q'.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
              (K'.mapId ⟨op U⟩).hom.toNatTrans.app ((q'.app Pt(G, U)).toFunctor.obj y)))) :
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (StackOver.ofSlice _ hGF hSF).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)
    let pr' : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X
        (StackOver.ofSlice _ hGB hSB).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)
    let j : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X := (groupSchemeActionProductMap G.X i).left
    let act' : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X
        (StackOver.ofSlice _ hGB hSB).X := coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩
    ∃ (κ : Cell((StackOver.ofSlice _ hGF hSF).X, (StackOver.ofSlice _ hGK' hSK').X;
          t.vcomp f, i.left.vcomp t'))
      (m : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X,
          (StackOver.ofSlice _ hGK' hSK').X; pr'.vcomp t', act'.vcomp t')),
      IsTwoCartesianWithCell t' t' pr' act' m ∧
      ∀ z, (CoGrothendieck.map f).map (squareCellComponent pr t pr t w₀ z) ≫
          squareCellComponent t f i.left t' κ ((CoGrothendieck.map pr).obj z) ≫
            (CoGrothendieck.map t').map (squareCellComponent pr i.left j act'
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) z) =
        squareCellComponent t f i.left t' κ ((CoGrothendieck.map pr).obj z) ≫
          (CoGrothendieck.map t').map (squareCellComponent pr i.left j pr'
            (productMapSndCell hGF hSF hGB hSB i) z) ≫
            squareCellComponent pr' t' act' t' m ((CoGrothendieck.map j).obj z) := by
  exact (exists_quotientLabelSquareCells hGF hSF hGB hSB hGK hSK hGK' hSK' α i eᵢ vᵢ
    q t e v q' t' e' v' d f eᵩ vᵩ θ cell hcell bij).elim fun κ h => h.elim fun m h =>
      ⟨κ, m, h.1, squareCell_compat_of_translate w₀ c κ cell (productMapSndCell hGF hSF hGB hSB i) m
        (h.2 _ (isQuotientLabelCell_of_labelIso q (t := t) e v
          (act := coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩)
          (pr := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF))
          (coherentActionTranslation hGF hSF) c w₀ g hg hu hw))⟩

/-- Let `α` be an equivariant map over `i` from a stack with trivial action to a stack with an action
`B` of `G`, let `q` and `q'` be transformations of these stacks to stacks without labels, giving maps `t`
and `t'`, and let `d` be a map, giving `f`, with `q ≫ d ≅ α ≫ q'`. Let `w₀` be the cell of `t` with the
projection given by the labels. There are a cell `κ` from `t ≫ f` to `i ≫ t'` and a cell of `t'` with the
projection and the action, for which this square is 2-Cartesian, such that `κ` carries `w₀` and the
equivariance cell of `α` to it. -/
theorem exists_quotientSquareCells
    {K₀ K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {B : LocallyDiscrete Lab(G) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K₀)).obj ⟨U⟩))
    (hSF : (One(G).comp (Drop(G).comp K₀)).IsStack (Scheme.fppfTopology.over S))
    (hGB : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp B).obj ⟨U⟩))
    (hSB : (One(G).comp B).IsStack (Scheme.fppfTopology.over S))
    (hGK : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K)).obj ⟨U⟩))
    (hSK : (One(G).comp (Drop(G).comp K)).IsStack (Scheme.fppfTopology.over S))
    (hGK' : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp (Drop(G).comp K')).obj ⟨U⟩))
    (hSK' : (One(G).comp (Drop(G).comp K')).IsStack (Scheme.fppfTopology.over S))
    (α : Drop(G).comp K₀ ⟶ B) (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGB hSB))
    (eᵢ : Cmp(G, α; i.left)) (vᵢ : Vert(eᵢ))
    (q : Drop(G).comp K₀ ⟶ Drop(G).comp K)
    (t : StackInGroupoids.Hom (StackOver.ofSlice _ hGF hSF).X (StackOver.ofSlice _ hGK hSK).X)
    (e : Cmp(G, q; t)) (v : Vert(e))
    (q' : B ⟶ Drop(G).comp K')
    (t' : StackInGroupoids.Hom (StackOver.ofSlice _ hGB hSB).X (StackOver.ofSlice _ hGK' hSK').X)
    (e' : Cmp(G, q'; t')) (v' : Vert(e'))
    (d : K ⟶ K')
    (f : StackInGroupoids.Hom (StackOver.ofSlice _ hGK hSK).X (StackOver.ofSlice _ hGK' hSK').X)
    (eᵩ : Cmp(G, Drop(G).whiskerLeft d; f)) (vᵩ : Vert(eᵩ))
    (θ : q ≫ Drop(G).whiskerLeft d ≅ α ≫ q')
    {aF : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
      (StackOver.ofSlice _ hGF hSF).X} (haF : aF = coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X
      (StackOver.ofSlice _ hGB hSB).X} (haX : aX = coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩)
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X, (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF), aF))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      HEq ((sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor V).map
            ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι (One(G).comp (Drop(G).comp K₀)) z.snd.1.base).map
          (((One(G).comp (Drop(G).comp K₀)).mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app z.snd.1.fiber)))
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGB hSB).X; aF.vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp aX))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGB hSB α i eᵢ aF aX cell V z)
    (w₀ : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X, (StackOver.ofSlice _ hGK hSK).X;
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) t,
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) t))
    (hw : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      HEq (e.inv.app ⟨V, z.snd⟩ ≫
          (show (sliceExtensionTotalComparison _).obj ⟨V, (t.app ⟨op V⟩).toFunctor.obj z.snd⟩ ⟶
              (sliceExtensionTotalComparison _).obj ⟨V, (t.app ⟨op V⟩).toFunctor.obj z.snd⟩ from
            ((w₀.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ≫ e.hom.app ⟨V, z.snd⟩).fiber
        ((trivialActionLabelIso (yonedaGrp.obj G) K₀ K q z.snd.1.base
            (sliceExtensionActionGroupPoint hGF hSF V z) z.snd.1.fiber).inv ≫
          (K.mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app _))
    {s : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X, (StackOver.ofSlice _ hGB hSB).X;
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) i.left,
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProductMap G.X i).left
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)))}
    (hs : s = productMapSndCell hGF hSF hGB hSB i)
    (bij : ∀ (U : Over S) (x y : B.obj Pt(G, U)), Function.Bijective
      (fun v : Σ g : (yonedaGrp.obj G).obj (op U),
          x ⟶ (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
        (show (q'.app Pt(G, U)).toFunctor.obj x ⟶ (q'.app Pt(G, U)).toFunctor.obj y from
          (q'.app Pt(G, U)).toFunctor.map v.2 ≫
            (q'.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
              (K'.mapId ⟨op U⟩).hom.toNatTrans.app ((q'.app Pt(G, U)).toFunctor.obj y)))) :
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (StackOver.ofSlice _ hGF hSF).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)
    let pr' : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X
        (StackOver.ofSlice _ hGB hSB).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)
    let j : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
        (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X := (groupSchemeActionProductMap G.X i).left
    ∃ (κ : Cell((StackOver.ofSlice _ hGF hSF).X, (StackOver.ofSlice _ hGK' hSK').X;
          t.vcomp f, i.left.vcomp t'))
      (m : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X,
          (StackOver.ofSlice _ hGK' hSK').X; pr'.vcomp t', aX.vcomp t')),
      IsTwoCartesianWithCell t' t' pr' aX m ∧
      ∀ z, (CoGrothendieck.map f).map (squareCellComponent pr t pr t w₀ z) ≫
          squareCellComponent t f i.left t' κ ((CoGrothendieck.map pr).obj z) ≫
            (CoGrothendieck.map t').map (squareCellComponent pr i.left j aX
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) z) =
        squareCellComponent t f i.left t' κ ((CoGrothendieck.map pr).obj z) ≫
          (CoGrothendieck.map t').map (squareCellComponent pr i.left j pr' s z) ≫
            squareCellComponent pr' t' aX t' m ((CoGrothendieck.map j).obj z) := by
  subst haF haX hs
  exact (exists_quotientSquareCells_of_labels hGF hSF hGB hSB hGK hSK hGK' hSK' α i eᵢ vᵢ
    q t e v q' t' e' v' d f eᵩ vᵩ θ c (sliceExtensionActionGroupPoint hGF hSF)
    (coherentActionTranslation_hasVerticalLabel hGF hSF) (fun V z ω hω =>
      ((sliceExtensionTotalComparison_map_vertical _ _).symm.trans hω) ▸
        labelledTotalForget_fixingArrow hGF hSF c V z (hc V z))
    cell hcell w₀ (fun V z ω hω =>
      Eq.subst (motive := fun k => HEq (e.inv.app ⟨V, z.snd⟩ ≫ k ≫ e.hom.app ⟨V, z.snd⟩).fiber
        ((trivialActionLabelIso (yonedaGrp.obj G) K₀ K q z.snd.1.base
            (sliceExtensionActionGroupPoint hGF hSF V z) z.snd.1.fiber).inv ≫
          (K.mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app _))
        ((sliceExtensionTotalComparison_map_vertical _ _).symm.trans hω) (hw V z)) bij)

end HodgeAtoms.Stack
