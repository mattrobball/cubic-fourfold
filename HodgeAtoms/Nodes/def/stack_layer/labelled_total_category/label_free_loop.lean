module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.label.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# The image without labels of a loop which only has a label
-/

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

local notation "Lab(" P ")" => Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Drop(" P ", " K ")" => (Grothendieck.forget
  (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "One(" P ")" => (P).singleObjSection.toFunctor.toPseudofunctor
local notation "Fgt(" P ", " K ")" =>
  labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K

/-- The unit comparison of a pseudofunctor without labels, restricted to trivial labels. -/
theorem mapId_hom_app_dropLabel (P : (Over S)ᵒᵖ ⥤ GrpCat.{r}) (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (U : Over S) (a : K.obj ⟨op U⟩) :
    ((One(P).comp Drop(P, K)).mapId ⟨op U⟩).hom.toNatTrans.app a =
      (K.mapId ⟨op U⟩).hom.toNatTrans.app a := by
  have key : ∀ {x y : LocallyDiscrete (Over S)ᵒᵖ} {f : x ⟶ y} (θ : f ⟶ f), K.map₂ θ = 𝟙 _ :=
    fun θ => (congrArg K.map₂ (Subsingleton.elim θ (𝟙 _))).trans (K.map₂_id _)
  have h : ((One(P).comp Drop(P, K)).mapId ⟨op U⟩).hom = (K.mapId ⟨op U⟩).hom := by
    change K.map₂ _ ≫ K.map₂ _ ≫ (K.mapId ⟨op U⟩).hom = (K.mapId ⟨op U⟩).hom
    rw [key, key, Category.id_comp, Category.id_comp]
  exact congrArg (fun k => k.toNatTrans.app a) h

/-- The inverse unit comparison of a pseudofunctor without labels, restricted to trivial labels. -/
theorem mapId_inv_app_dropLabel (P : (Over S)ᵒᵖ ⥤ GrpCat.{r}) (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (U : Over S) (a : K.obj ⟨op U⟩) :
    ((One(P).comp Drop(P, K)).mapId ⟨op U⟩).inv.toNatTrans.app a =
      (K.mapId ⟨op U⟩).inv.toNatTrans.app a := by
  let e := (Cat.Hom.toNatIso ((One(P).comp Drop(P, K)).mapId ⟨op U⟩)).app a
  let e' := (Cat.Hom.toNatIso (K.mapId ⟨op U⟩)).app a
  have h : e.hom = e'.hom := mapId_hom_app_dropLabel P K U a
  exact congrArg (fun k => k.inv) (Iso.ext h : e = e')

local notation "Mid(" P ", " K ", " U "; " g ", " a ")" =>
  (⟨U, ((Drop(P, K)).map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj a⟩ :
    (One(P).comp Drop(P, K)).CoGrothendieck)

private theorem eq_hom_of_inv_comp {T : Type*} [Category* T] {x y : T} (e : x ≅ y) {L : x ⟶ y}
    (h : e.inv ≫ L = 𝟙 _) : L = e.hom :=
  ((Iso.inv_comp_eq e).1 h).trans (Category.comp_id _)

/-- An arrow over the identity followed by the arrow with label `g` has label `g`. -/
private theorem unit_hasVerticalLabel {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {V : C} {U : Over S}
    (hU : U.left = V) (g : P.obj (op U)) (b : B.obj ⟨(P).singleObjSection.toFunctor.obj (op U)⟩)
    {x : (One(P).comp B).CoGrothendieck}
    (κ : x ⟶ ⟨U, (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b⟩)
    (h : (Over.forget S).IsHomLift (𝟙 V) κ.base) :
    HasVerticalLabel (y := ⟨U, b⟩) V g
      (Inc(P, B).map κ ≫ Inc(P, B).map (eqToHom rfl) ≫ labelArrow B g b) :=
  (hasVerticalLabel_eqToHom_labelArrow hU g b rfl).map_comp κ h

/-- An arrow over the identity followed by the arrow with label `g` has label `g`. -/
private theorem loop_hasVerticalLabel {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {V : C}
    {U : Over S} (hU : U.left = V) (a : K.obj ⟨op U⟩) (g : P.obj (op U))
    (κ : (⟨U, a⟩ : (One(P).comp Drop(P, K)).CoGrothendieck) ⟶ Mid(P, K, U; g, a)) (hκ : κ.base = 𝟙 U) :
    HasVerticalLabel (P := P) (B := Drop(P, K)) (x := ⟨U, a⟩) (y := ⟨U, a⟩) V g
      (Inc(P, Drop(P, K)).map κ ≫ Inc(P, Drop(P, K)).map (eqToHom (rfl : Mid(P, K, U; g, a) = _)) ≫
        labelArrow Drop(P, K) g a) := by
  have h : (Over.forget S).IsHomLift (𝟙 V) κ.base := hκ.symm ▸ over_vertical_id hU
  exact unit_hasVerticalLabel (B := Drop(P, K)) hU g a κ h

/-- Without its label, the arrow with label `g` is the unit comparison. -/
theorem labelledTotalForget_labelArrow {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {U : Over S}
    (g : P.obj (op U)) (b : K.obj ⟨op U⟩) :
    Fgt(P, K).map (labelArrow Drop(P, K) g b) = Fgt(P, K).map (Inc(P, Drop(P, K)).map
      ((CoGrothendieck.ι (One(P).comp Drop(P, K)) U).map
        (((One(P).comp Drop(P, K)).mapId ⟨op U⟩).hom.toNatTrans.app b))) := by
  let I := CoGrothendieck.ι (One(P).comp Drop(P, K)) U ⋙ Inc(P, Drop(P, K)) ⋙ Fgt(P, K)
  let e := I.mapIso ((Cat.Hom.toNatIso ((One(P).comp Drop(P, K)).mapId ⟨op U⟩)).app b)
  have h := forget_unit_labelArrow (K := K) g b rfl _ HEq.rfl
  have h₁ : e.inv ≫ Fgt(P, K).map (labelArrow Drop(P, K) g b) = 𝟙 _ := by
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (Fgt(P, K).map_comp _ _).symm
    refine congrArg (fun k => _ ≫ Fgt(P, K).map k) ?_
    exact ((congrArg (fun k => k ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm
  exact eq_hom_of_inv_comp e h₁

/-- Let `q` be a map between stacks without labels which is given on labelled arrows. A loop which is the
identity without its label `g` is sent by `q`, after forgetting labels, to the automorphism given by
`g`. -/
theorem labelledTotalForget_labelledArrowMap_loop {K₀ K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : Drop(P, K₀) ⟶ Drop(P, K)) {V : C} {U : Over S} (hU : U.left = V) (a : K₀.obj ⟨op U⟩)
    (g : P.obj (op U))
    (ψ : Inc(P, Drop(P, K₀)).obj ⟨U, a⟩ ⟶ Inc(P, Drop(P, K₀)).obj ⟨U, a⟩)
    (hg : HasVerticalLabel (P := P) (B := Drop(P, K₀)) (x := ⟨U, a⟩) (y := ⟨U, a⟩) V g ψ)
    (hψ : Fgt(P, K₀).map ψ = 𝟙 _) :
    Fgt(P, K).map (labelledArrowMap q ψ) = Fgt(P, K).map (Inc(P, Drop(P, K)).map
      ((CoGrothendieck.ι (One(P).comp Drop(P, K)) U).map
        (show ((One(P).whiskerLeft q).app ⟨op U⟩).toFunctor.obj a ⟶
            ((One(P).whiskerLeft q).app ⟨op U⟩).toFunctor.obj a from
          (trivialActionLabelIso P K₀ K q U g a).hom))) := by
  let J₀ := CoGrothendieck.ι (One(P).comp Drop(P, K₀)) U
  let J := CoGrothendieck.ι (One(P).comp Drop(P, K)) U
  let qU := (q.app ⟨(P).singleObjSection.toFunctor.obj (op U)⟩).toFunctor
  let n₀ := ((One(P).comp Drop(P, K₀)).mapId ⟨op U⟩).inv.toNatTrans.app a
  let κ : (⟨U, a⟩ : (One(P).comp Drop(P, K₀)).CoGrothendieck) ⟶ Mid(P, K₀, U; g, a) := J₀.map n₀
  let ℓ := labelArrow Drop(P, K₀) g a
  let ψ₀ : Inc(P, Drop(P, K₀)).obj ⟨U, a⟩ ⟶ Inc(P, Drop(P, K₀)).obj ⟨U, a⟩ :=
    Inc(P, Drop(P, K₀)).map κ ≫ Inc(P, Drop(P, K₀)).map (eqToHom (rfl : Mid(P, K₀, U; g, a) = _)) ≫ ℓ
  have h₀ : ψ = ψ₀ := by
    refine labelled_hom_ext ψ ψ₀ (HasVerticalLabel.label_eq hg ?_)
      (hψ.trans (forget_unit_labelArrow g a rfl κ HEq.rfl).symm)
    exact loop_hasVerticalLabel hU a g κ rfl
  have h₁ : labelledArrowMap q ψ₀ = Inc(P, Drop(P, K)).map (J.map (qU.map n₀)) ≫ labelledArrowMap q ℓ := by
    refine (congrArg (labelledArrowMap q) (congrArg (fun k => _ ≫ k)
      ((congrArg (fun k => k ≫ ℓ) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.id_comp _)))).trans ?_
    refine (labelledArrowMap_comp q _ _).trans (congrArg (fun k => k ≫ _) ?_)
    refine (labelledArrowMap_map q κ).trans (congrArg Inc(P, Drop(P, K)).map ?_)
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι _ _ _
  let nat := (q.naturality (singleObjSectionLabel (op U) g).toLoc).hom.toNatTrans.app a
  have h₂ : labelledArrowMap q ψ₀ = Inc(P, Drop(P, K)).map (J.map (qU.map n₀ ≫ nat)) ≫
      labelArrow Drop(P, K) g (qU.obj a) := by
    have h := labelArrow_naturality q g a (qU.map n₀) (𝟙 (qU.obj a))
    refine h₁.trans (Eq.trans ?_ (h.symm.trans ?_))
    · refine congrArg (fun k => _ ≫ k) ?_
      refine (Category.comp_id _).symm.trans (congrArg (fun k => _ ≫ k) ?_)
      exact ((congrArg Inc(P, Drop(P, K)).map (J.map_id _)).trans
        (CategoryTheory.Functor.map_id _ _)).symm
    · refine congrArg (fun k => Inc(P, Drop(P, K)).map (J.map (qU.map n₀ ≫ k)) ≫ _) ?_
      exact (congrArg (fun k => nat ≫ k) (CategoryTheory.Functor.map_id
        ((Drop(P, K)).map (singleObjSectionLabel (op U) g).toLoc).toFunctor (qU.obj a))).trans
          (Category.comp_id _)
  have h₃ := (congrArg Fgt(P, K).map (h₀ ▸ h₂ : labelledArrowMap q ψ = _)).trans
    ((Fgt(P, K).map_comp _ _).trans (congrArg (fun k => _ ≫ k)
      (labelledTotalForget_labelArrow g (qU.obj a))))
  refine h₃.trans ((Fgt(P, K).map_comp _ _).symm.trans (congrArg Fgt(P, K).map
    ((Inc(P, Drop(P, K)).map_comp _ _).symm.trans (congrArg Inc(P, Drop(P, K)).map
      ((J.map_comp _ _).symm.trans (congrArg J.map ?_))))))
  refine Eq.trans ?_ (trivialActionLabelIso_hom P K₀ K q U g a).symm
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg₂ (fun k l => k ≫ nat ≫ l) (congrArg qU.map (mapId_inv_app_dropLabel P K₀ U a))
    (mapId_hom_app_dropLabel P K U (qU.obj a))

end HodgeAtoms.Stack
