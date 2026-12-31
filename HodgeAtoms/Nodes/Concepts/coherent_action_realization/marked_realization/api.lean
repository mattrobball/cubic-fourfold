module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category

import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_translation.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.labelled_realization.api
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A translation natural for every compatible arrow of the total category restricts
to the translation for the slice extension action. -/
theorem dmActionRealizesCoherentAction_of_totalTranslation
    {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
        MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U, IsGroupoid (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (s : StrictSliceGroupAction G ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B))
    (act : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG hS).X
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG hS).toBase)
    (hm : act.smul = sliceExtensionActionMorphism hG hS s)
    (τ : ∀ (x : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck)
      (g : (yonedaGrp.obj G).obj (op x.base)),
      (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).obj (s.totalObj x g) ⟶
        (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).obj x)
    (hb : ∀ x g, (τ x g).base =
      eqToHom (labelledTotalInclusion_obj_base B (yonedaGrp.obj G).singleObjSection.toFunctor (s.totalObj x g)) ≫
        (singleObjSectionLabel (op x.base) g).op ≫
        eqToHom (labelledTotalInclusion_obj_base B (yonedaGrp.obj G).singleObjSection.toFunctor x).symm)
    (hn : ∀ {x y : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
      (hg : (yonedaGrp.obj G).map f.base.op k = g),
      (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor).map f) :
    DmActionRealizesCoherentAction
      (X := ⟨((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B), hG, hS⟩) act ⟨B, rfl⟩ := by
  let point := Pseudofunctor.CoGrothendieck.map
      (groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG hS)) ⋙
        sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)
  refine dmActionRealizesCoherentAction_of_labelledTrans (B := B) hG hS s act hm
    { app := fun z => τ (point.obj z) (sliceExtensionActionGroupPoint hG hS z.base z.fiber)
      naturality := ?_ } (fun z => hb (point.obj z) _)
  intro z z' f
  obtain ⟨hg, he⟩ := sliceExtensionActionMorphism_totalComparison_map hG hS s f
  rw [Functor.comp_map, he]
  exact hn (point.map f) (g := sliceExtensionActionGroupPoint hG hS z.base z.fiber)
    (k := sliceExtensionActionGroupPoint hG hS z'.base z'.fiber) hg

variable {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false

local notation "Bₘ" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "Jₘ" => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Fₘ" => (Jₘ).toPseudofunctor.comp Bₘ
local notation "Lₘ" => labelledTotalInclusion Bₘ Jₘ

local notation "σₘ" => (fun (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) =>
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
    (fun ξ => hP U g ξ.obj ξ.property) : (Fₘ).obj ⟨op U⟩ ⥤ (Fₘ).obj ⟨op U⟩))

/-- Postcomposition gives a compatible family of total translations on the unit section. -/
theorem markedLabelRealization
    (hG : ∀ U, IsGroupoid ((Fₘ).obj ⟨U⟩))
    (hS : (Fₘ).IsStack (Scheme.fppfTopology.over S))
    (s : StrictSliceGroupAction T Fₘ)
    (hs : ∀ U, s.fiberAction U = (restrictMarkedMapStrictSliceAction T Y A n P hP).fiberAction U)
    (act : DmStackGroupAction (G := T.X) (StackOver.ofSlice Fₘ hG hS).X
      (StackOver.ofSlice Fₘ hG hS).toBase)
    (hm : act.smul = sliceExtensionActionMorphism hG hS s) :
    DmActionRealizesCoherentAction (X := ⟨Fₘ, hG, hS⟩) act ⟨Bₘ, rfl⟩ := by
  let H (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :=
    ((s.fiberAction_V U ▸ (s.fiberAction U).ρ g).asHom).toFunctor
  have e (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) : H U g = σₘ U g := by
    have aux (a : Action Cat.{u,u+1} ((yonedaGrp.obj T).obj (op U)))
        (ha : a = (restrictMarkedMapStrictSliceAction T Y A n P hP).fiberAction U)
        (hv : a.V = (Fₘ).obj ⟨op U⟩) :
        ((hv ▸ a.ρ g).asHom).toFunctor = σₘ U g := by
      subst a
      rfl
    exact aux _ (hs U) (s.fiberAction_V U)
  let τ (x : (Fₘ).CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)) :
      (Lₘ).obj (s.totalObj x g) ⟶ (Lₘ).obj x :=
    markedLabelTranslation T Y A n P hP x g (H x.base g) (e x.base g)
  have hn {x y : (Fₘ).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj T).obj (op x.base)} {k : (yonedaGrp.obj T).obj (op y.base)}
      (hg : (yonedaGrp.obj T).map f.base.op k = g) :
      (Lₘ).map (s.totalMap f hg) ≫ τ y k = τ x g ≫ (Lₘ).map f := by
    have p := congrArg (fun K => K.obj y.fiber) (s.act_pull f.base k)
    rw [hg] at p
    exact markedLabelTranslation_natural T Y A n P hP f hg
      (H x.base g) (e x.base g) (H y.base k) (e y.base k) p.symm
  exact dmActionRealizesCoherentAction_of_totalTranslation (B := Bₘ) hG hS s act hm τ
    (by
      intro x g
      change (singleObjSectionLabel (op x.base) g).op = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]) hn

/-- On any invariant full slice of marked maps, the descended strict action realizes the
coherent postcomposition action. -/
theorem restrictMarkedMap_dmActionRealizesCoherentAction
    (hG : ∀ U, IsGroupoid (P.fullsubcategory.obj ⟨U⟩))
    (hS : P.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    (act : DmStackGroupAction (G := T.X) (StackOver.ofSlice P.fullsubcategory hG hS).X
      (StackOver.ofSlice P.fullsubcategory hG hS).toBase)
    (hm : act.smul = sliceExtensionActionMorphism hG hS
      (restrictMarkedMapStrictSliceAction T Y A n P hP)) :
    DmActionRealizesCoherentAction (X := ⟨P.fullsubcategory, hG, hS⟩) act
      (restrictMarkedMapCoherentAction A n P hP) := by
  have aux (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) (p : Fₘ = F)
      (s : StrictSliceGroupAction T F)
      (hs : ∀ U, s.fiberAction U = (restrictMarkedMapStrictSliceAction T Y A n P hP).fiberAction U)
      (g : ∀ U, IsGroupoid (F.obj ⟨U⟩)) (w : F.IsStack (Scheme.fppfTopology.over S))
      (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice F g w).X
        (StackOver.ofSlice F g w).toBase)
      (m : a.smul = sliceExtensionActionMorphism g w s) :
      DmActionRealizesCoherentAction (X := ⟨F, g, w⟩) a ⟨Bₘ, p⟩ := by
    subst F
    exact markedLabelRealization T Y A n P hP g w s hs a m
  exact aux P.fullsubcategory (restrictMarkedMapCoherentAction A n P hP).restrict
    (restrictMarkedMapStrictSliceAction T Y A n P hP) (fun _ => rfl) hG hS act hm

end HodgeAtoms
