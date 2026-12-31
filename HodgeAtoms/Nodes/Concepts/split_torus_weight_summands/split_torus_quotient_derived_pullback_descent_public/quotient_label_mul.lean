module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp

public section

open CategoryTheory Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- The label isomorphism of a strong transformation from a trivial action is multiplicative
in the group label. -/
theorem trivialActionLabelIso_mul {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g₁ g₂ : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    (trivialActionLabelIso P F Z q U (g₁ * g₂) x).hom =
      (trivialActionLabelIso P F Z q U g₁ x).hom ≫
        (trivialActionLabelIso P F Z q U g₂ x).hom := by
  let d : LocallyDiscrete Cᵒᵖ := ⟨op U⟩
  let a : LocallyDiscrete (Grothendieck (deloopedPresheaf P)) :=
    (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
  let f₁ : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g₁⟩).toLoc
  let f₂ : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g₂⟩).toLoc
  let fg : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g₁ * g₂⟩).toLoc
  have hfg : f₂ ≫ f₁ = fg := by
    change (singleObjSectionLabel (op U) g₂).toLoc ≫
        (singleObjSectionLabel (op U) g₁).toLoc =
      (singleObjSectionLabel (op U) (g₁ * g₂)).toLoc
    rw [← Quiver.Hom.comp_toLoc]
    exact congrArg Quiver.Hom.toLoc (singleObjSectionLabel_comp (op U) g₁ g₂)
  let E := Grothendieck.forget (deloopedPresheaf P)
  let A := (trivialCoherentAction P F).action
  let B := (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z
  let qU : F.obj ⟨op U⟩ ⥤ Z.obj ⟨op U⟩ := (q.app a).toFunctor
  let T := (F.map (𝟙 d)).toFunctor
  let TZ := (Z.map (𝟙 d)).toFunctor
  let u : x ⟶ T.obj x := (F.mapId ⟨op U⟩).inv.toNatTrans.app x
  let eZ := Z.mapId ⟨op U⟩
  let eZy : TZ.obj (qU.obj x) ⟶ qU.obj x := eZ.hom.toNatTrans.app (qU.obj x)
  let eZT : TZ.obj (TZ.obj (qU.obj x)) ⟶ TZ.obj (qU.obj x) :=
    eZ.hom.toNatTrans.app (TZ.obj (qU.obj x))
  let N₁ : qU.obj (T.obj x) ⟶ TZ.obj (qU.obj x) :=
    (q.naturality f₁).hom.toNatTrans.app x
  let N₂ : qU.obj (T.obj x) ⟶ TZ.obj (qU.obj x) :=
    (q.naturality f₂).hom.toNatTrans.app x
  let N₁T : qU.obj (T.obj (T.obj x)) ⟶ TZ.obj (qU.obj (T.obj x)) :=
    (q.naturality f₁).hom.toNatTrans.app (T.obj x)
  let Nfg : qU.obj (T.obj x) ⟶ TZ.obj (qU.obj x) :=
    (q.naturality fg).hom.toNatTrans.app x
  let v : qU.obj x ⟶ TZ.obj (qU.obj x) := qU.map u ≫ N₂
  have hcomp : Nfg =
      qU.map ((A.mapComp' f₂ f₁ fg hfg).hom.toNatTrans.app x) ≫ N₁T ≫
        TZ.map N₂ ≫
        (B.mapComp' f₂ f₁ fg hfg).inv.toNatTrans.app (qU.obj x) :=
    StrongTrans.naturality_comp'_hom_app q f₂ f₁ fg hfg x
  have hcA : (A.mapComp' f₂ f₁ fg hfg).hom.toNatTrans.app x = T.map u := by
    have h0 : A.mapComp' f₂ f₁ fg hfg =
        F.mapComp' (𝟙 d) (𝟙 d) (𝟙 d) (Bicategory.Strict.id_comp (𝟙 d)) :=
      compToPseudofunctor_mapComp' E F f₂ f₁ fg hfg
    exact (congrArg (fun e => e.hom.toNatTrans.app x) h0).trans
      (mapComp'_id_comp_hom_app F (𝟙 d) x)
  have hcB : (B.mapComp' f₂ f₁ fg hfg).inv.toNatTrans.app (qU.obj x) = eZT := by
    have h0 : B.mapComp' f₂ f₁ fg hfg =
        Z.mapComp' (𝟙 d) (𝟙 d) (𝟙 d) (Bicategory.Strict.id_comp (𝟙 d)) :=
      compToPseudofunctor_mapComp' E Z f₂ f₁ fg hfg
    exact (congrArg (fun e => e.inv.toNatTrans.app (qU.obj x)) h0).trans
      (mapComp'_comp_id_inv_app Z (𝟙 d) (qU.obj x))
  have hnat₁ : qU.map (T.map u) ≫ N₁T = N₁ ≫ TZ.map (qU.map u) :=
    ((q.naturality f₁).hom.toNatTrans).naturality u
  have heZnat : TZ.map v ≫ eZT = eZy ≫ v := by
    have h := (eZ.hom.toNatTrans).naturality v
    simpa only [eZy, eZT, Cat.Hom.id_toFunctor, Functor.id_map] using h
  have hLHS : (trivialActionLabelIso P F Z q U (g₁ * g₂) x).hom =
      qU.map u ≫ Nfg ≫ eZy := by
    simpa only [qU, u, eZ, eZy, T, Nfg, fg, d] using
      trivialActionLabelIso_hom P F Z q U (g₁ * g₂) x
  have hR₁ : (trivialActionLabelIso P F Z q U g₁ x).hom =
      qU.map u ≫ N₁ ≫ eZy := by
    simpa only [qU, u, eZ, eZy, T, N₁, f₁, d] using
      trivialActionLabelIso_hom P F Z q U g₁ x
  have hR₂ : (trivialActionLabelIso P F Z q U g₂ x).hom =
      qU.map u ≫ N₂ ≫ eZy := by
    simpa only [qU, u, eZ, eZy, T, N₂, f₂, d] using
      trivialActionLabelIso_hom P F Z q U g₂ x
  rw [hLHS, hR₁, hR₂]
  rw [hcomp, hcA, hcB]
  simp only [Category.assoc]
  have bridge1 : qU.map u ≫ (qU.map (T.map u) ≫ (N₁T ≫ (TZ.map N₂ ≫ (eZT ≫ eZy)))) =
      qU.map u ≫ ((qU.map (T.map u) ≫ N₁T) ≫ (TZ.map N₂ ≫ (eZT ≫ eZy))) := by
    simp only [Category.assoc]
  have rw1 : qU.map u ≫ ((qU.map (T.map u) ≫ N₁T) ≫ (TZ.map N₂ ≫ (eZT ≫ eZy))) =
      qU.map u ≫ ((N₁ ≫ TZ.map (qU.map u)) ≫ (TZ.map N₂ ≫ (eZT ≫ eZy))) := by
    rw [hnat₁]
  have bridge2 : qU.map u ≫ ((N₁ ≫ TZ.map (qU.map u)) ≫ (TZ.map N₂ ≫ (eZT ≫ eZy))) =
      qU.map u ≫ (N₁ ≫ ((TZ.map (qU.map u) ≫ TZ.map N₂) ≫ (eZT ≫ eZy))) := by
    simp only [Category.assoc]
  have rw2 : qU.map u ≫ (N₁ ≫ ((TZ.map (qU.map u) ≫ TZ.map N₂) ≫ (eZT ≫ eZy))) =
      qU.map u ≫ (N₁ ≫ (TZ.map v ≫ (eZT ≫ eZy))) := by
    rw [← Functor.map_comp]
  have bridge3 : qU.map u ≫ (N₁ ≫ (TZ.map v ≫ (eZT ≫ eZy))) =
      qU.map u ≫ (N₁ ≫ ((TZ.map v ≫ eZT) ≫ eZy)) := by
    simp only [Category.assoc]
  have rw3 : qU.map u ≫ (N₁ ≫ ((TZ.map v ≫ eZT) ≫ eZy)) =
      qU.map u ≫ (N₁ ≫ ((eZy ≫ v) ≫ eZy)) := by
    rw [heZnat]
  have fin : qU.map u ≫ (N₁ ≫ ((eZy ≫ v) ≫ eZy)) =
      qU.map u ≫ N₁ ≫ eZy ≫ qU.map u ≫ N₂ ≫ eZy := by
    simp only [Category.assoc, v]
  exact bridge1.trans (rw1.trans (bridge2.trans (rw2.trans (bridge3.trans (rw3.trans fin)))))

end HodgeAtoms.Stack
