module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The points of the action product and the labels of arrows
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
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

local notation "Inc(" G ", " B ")" => labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor
/-- The labelled object of a point. -/
local notation "Ob(" G ", " B ", " V "; " y ")" =>
  Functor.obj Inc(G, B) (Functor.obj (sliceExtensionTotalComparison (One(G).comp B)) ⟨V, y⟩)
/-- The labelled arrow without label given by an arrow of a fibre. -/
local notation "Ar(" G ", " B ", " V "; " k ")" => Inc(G, B).map
  ((sliceExtensionTotalComparison (One(G).comp B)).map
    ((CoGrothendieck.ι (sliceExtension (One(G).comp B)) V).map k))

/-- Two points of the action product whose second components are related by an arrow, along which the
points of the group correspond, are related by an arrow over it. -/
theorem exists_action_point_hom {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) (V : Scheme.{u})
    (z z' : (groupSchemeActionProduct G.X (StackOver.ofSlice F hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a : z.snd ⟶ z'.snd)
    (h : sliceExtensionActionGroupPoint hG hS V z =
      (yonedaGrp.obj G).map a.1.base.op (sliceExtensionActionGroupPoint hG hS V z')) :
    ∃ f : z ⟶ z', f.snd = a := by
  have h₁ : eqToHom z.snd.2 ≫ z.fst.down.as = a.1.base.left ≫ eqToHom z'.snd.2 ≫ z'.fst.down.as :=
    congrArg (fun k : z.snd.1.base ⟶ G.X => k.left) h
  have h₂ : a.1.base.left ≫ eqToHom z'.snd.2 = eqToHom z.snd.2 := by
    have h₃ : (totalProj F).map a.1 = _ := @IsHomLift.fac' _ _ _ _ (totalProj F) _ _ _ _ (𝟙 V) a.1 a.2
    have h₄ : a.1.base.left = eqToHom z.snd.2 ≫ 𝟙 V ≫ eqToHom z'.snd.2.symm := h₃
    rw [h₄]
    simp
  have h₅ : z.fst.down.as = z'.fst.down.as := by
    refine (cancel_epi (eqToHom z.snd.2)).mp (h₁.trans ?_)
    rw [← Category.assoc, h₂]
  have h₆ : z.fst = z'.fst := ULift.ext (Discrete.ext h₅)
  exact ⟨⟨eqToHom h₆, a, HodgeAtoms.schemeStack_hom_subsingleton (S := S) ⟨op V⟩ _ _⟩, rfl⟩

/-- Every labelled arrow over the identity between two points becomes an arrow without label after the
translation of a point of the action product. -/
theorem exists_translation_comp_eq_map {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete Lab(G) ⥤ᵖ Cat.{u, u + 1}}
    (hGB : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp B).obj ⟨U⟩))
    (hSB : (One(G).comp B).IsStack (Scheme.fppfTopology.over S)) (V : Scheme.{u})
    (x y : (sliceExtension (One(G).comp B)).obj ⟨op V⟩) (ψ : Ob(G, B, V; x) ⟶ Ob(G, B, V; y))
    (hψ : (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ)) :
    ∃ (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X.toSchPseudofunctor.obj ⟨op V⟩)
      (f : ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
        ⟨op V⟩).toFunctor.obj z ⟶ x)
      (k : ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app ⟨op V⟩).toFunctor.obj z ⟶ y),
      (show Ob(G, B, V; ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app ⟨op V⟩).toFunctor.obj z) ⟶
          Ob(G, B, V; ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
            ⟨op V⟩).toFunctor.obj z)
        from (coherentActionTranslation hGB hSB).hom.app ⟨V, z⟩) ≫ Ar(G, B, V; f) ≫ ψ =
          Ar(G, B, V; k) := by
  have hℓ := hasVerticalLabel_self ψ x.2 hψ
  obtain ⟨g, hg⟩ := exists_label_of_groupPoint ⟨One(G).comp B, hGB, hSB⟩ G ⟨V, x⟩
    (labelledArrowLabel ψ)⁻¹
  let z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X.toSchPseudofunctor.obj ⟨op V⟩ :=
    ⟨g.1, x, g.2⟩
  have hz := coherentActionTranslation_hasVerticalLabel hGB hSB V z
  have hz' : HasVerticalLabel
      (x := pointTotal (coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩) V z)
      (y := (sliceExtensionTotalComparison (One(G).comp B)).obj ⟨V, x⟩) V
      ((labelledArrowLabel ψ)⁻¹) ((coherentActionTranslation hGB hSB).hom.app ⟨V, z⟩) := hg ▸ hz
  have hc := hz'.comp hℓ
  rw [inv_mul_cancel] at hc
  obtain ⟨k, hk, hk'⟩ := hc.exists_map_eq
  refine ⟨z, 𝟙 x, ⟨k, totalProj_vertical_of_base k hk⟩, ?_⟩
  have h₁ : Ar(G, B, V; 𝟙 x) = 𝟙 _ :=
    (congrArg (fun k => Inc(G, B).map ((sliceExtensionTotalComparison _).map k))
      ((CoGrothendieck.ι (sliceExtension (One(G).comp B)) V).map_id x)).trans
        ((congrArg Inc(G, B).map ((sliceExtensionTotalComparison _).map_id _)).trans (Inc(G, B).map_id _))
  have h₂ : ∀ k' : ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app ⟨op V⟩).toFunctor.obj z ⟶ y,
      Ar(G, B, V; k') = Inc(G, B).map k'.1 := fun k' =>
    congrArg Inc(G, B).map (sliceExtensionTotalComparison_map_vertical (One(G).comp B) k')
  refine Eq.trans ?_ (hk'.symm.trans (h₂ ⟨k, totalProj_vertical_of_base k hk⟩).symm)
  exact congrArg (fun k => _ ≫ k) ((congrArg (fun k => k ≫ ψ) h₁).trans (Category.id_comp ψ))

/-- If an arrow between the second components of two points of the action product and an arrow between
their translates correspond under the translation, then the first comes from an arrow of points. -/
theorem exists_action_point_hom_of_translation {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete Lab(G) ⥤ᵖ Cat.{u, u + 1}}
    (hGB : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((One(G).comp B).obj ⟨U⟩))
    (hSB : (One(G).comp B).IsStack (Scheme.fppfTopology.over S)) (V : Scheme.{u})
    (z z' : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGB hSB)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (a : ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
        ⟨op V⟩).toFunctor.obj z ⟶
      ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
        ⟨op V⟩).toFunctor.obj z')
    (b : ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app ⟨op V⟩).toFunctor.obj z ⟶
      ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app ⟨op V⟩).toFunctor.obj z')
    (h : (show Ob(G, B, V; ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app
              ⟨op V⟩).toFunctor.obj z) ⟶
          Ob(G, B, V; ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
            ⟨op V⟩).toFunctor.obj z)
        from (coherentActionTranslation hGB hSB).hom.app ⟨V, z⟩) ≫ Ar(G, B, V; a) =
      Ar(G, B, V; b) ≫
        (show Ob(G, B, V; ((coherentActionSliceMorphism hGB hSB ⟨B, rfl⟩).app
              ⟨op V⟩).toFunctor.obj z') ⟶
          Ob(G, B, V; ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
            ⟨op V⟩).toFunctor.obj z')
        from (coherentActionTranslation hGB hSB).hom.app ⟨V, z'⟩)) :
    ∃ f : z ⟶ z', ((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGB hSB)).app
        ⟨op V⟩).toFunctor.map f = a := by
  have ha : Ar(G, B, V; a) = Inc(G, B).map a.1 :=
    congrArg Inc(G, B).map (sliceExtensionTotalComparison_map_vertical (One(G).comp B) a)
  have hb : Ar(G, B, V; b) = Inc(G, B).map b.1 :=
    congrArg Inc(G, B).map (sliceExtensionTotalComparison_map_vertical (One(G).comp B) b)
  have va := totalProj_vertical_base a.1 a.2
  have vb := totalProj_vertical_base b.1 b.2
  have h₁ := (coherentActionTranslation_hasVerticalLabel hGB hSB V z).comp_map a.1 va
  have h₂ := ((coherentActionTranslation_hasVerticalLabel hGB hSB V z').map_comp b.1 vb).pull
    a.1.base va
  have h₃ : (coherentActionTranslation hGB hSB).hom.app ⟨V, z⟩ ≫ Inc(G, B).map a.1 =
      Inc(G, B).map b.1 ≫ (coherentActionTranslation hGB hSB).hom.app ⟨V, z'⟩ :=
    ((congrArg (fun k => _ ≫ k) ha).symm.trans h).trans (congrArg (fun k => k ≫ _) hb)
  have h₄ := h₁.unique (h₃.symm ▸ h₂)
  obtain ⟨f, hf⟩ := exists_action_point_hom hGB hSB V z z' a h₄
  exact ⟨f, hf⟩

end HodgeAtoms.Stack
