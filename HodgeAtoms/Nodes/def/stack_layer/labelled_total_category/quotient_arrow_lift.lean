module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.label_free_image
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_arrows.api

/-!
# Arrows between the images of points under a quotient map lift to labelled arrows
-/

public section

open CategoryTheory Opposite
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
local notation "Ext(" P ", " B ")" =>
  sliceExtension ((P).singleObjSection.toFunctor.toPseudofunctor.comp B)
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "Fgt(" P ", " K ")" =>
  labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K
local notation "Cmp(" P ", " α "; " i ")" =>
  Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
local notation "F(" a ", " V "; " y ")" =>
  (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.obj y
local notation "Pt(" P ", " U ")" => (P).singleObjSection.toFunctor.obj (op U)
/-- The arrows between the images of points under `q` are given by exactly one label and arrow. -/
local notation "Bij(" P ", " B ", " K "; " q ")" => ∀ (U : Over S) (x y : (B).obj ⟨Pt(P, U)⟩),
  Function.Bijective (fun v : Σ g : (P).obj (op U),
      x ⟶ ((B).map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
    (show ((q).app ⟨Pt(P, U)⟩).toFunctor.obj x ⟶ ((q).app ⟨Pt(P, U)⟩).toFunctor.obj y from
      ((q).app ⟨Pt(P, U)⟩).toFunctor.map v.2 ≫
        ((q).naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
          ((K).mapId ⟨op U⟩).hom.toNatTrans.app (((q).app ⟨Pt(P, U)⟩).toFunctor.obj y)))

/-- Two objects of a slice with an arrow over the identity between them are equal. -/
theorem over_eq_of_vertical {V : C} {a b : Over S} (β : a ⟶ b)
    (h : (Over.forget S).IsHomLift (𝟙 V) β) : ∃ e : a = b, β = eqToHom e := by
  have ha : a.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) β
  have hb : b.left = V := IsHomLift.codomain_eq (Over.forget S) (𝟙 V) β
  have hf : β.left = eqToHom ha ≫ 𝟙 V ≫ eqToHom hb.symm := IsHomLift.fac' (Over.forget S) (𝟙 V) β
  have hw := Over.w β
  obtain ⟨L, ⟨⟨⟩⟩, s⟩ := a
  obtain ⟨L', ⟨⟨⟩⟩, s'⟩ := b
  change L = V at ha
  subst ha
  change L' = L at hb
  subst hb
  have hf' : β.left = 𝟙 _ := by simpa using hf
  have hs : s = s' := by
    have hw' : β.left ≫ s' = s := hw
    rw [hf'] at hw'
    exact hw'.symm.trans (Category.id_comp s')
  subst hs
  exact ⟨rfl, Over.OverMorphism.ext hf'⟩

/-- An arrow of a slice which is an identification of equal objects lies over the identity. -/
theorem over_vertical_of_eqToHom {V : C} {a b : Over S} (β : a ⟶ b) (ha : a.left = V) (h : a = b)
    (hβ : β = eqToHom h) : (Over.forget S).IsHomLift (𝟙 V) β := by
  subst h
  rw [hβ, eqToHom_refl]
  exact over_vertical_id ha

variable {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- Every arrow over the identity of `V` between the images of two points under `q` is the image of
exactly one labelled arrow over the identity of `V`. -/
theorem existsUnique_labelledArrow_vertical (q : B ⟶ Drop(P, K)) (bij : Bij(P, B, K; q)) {V : C}
    (x y : ((P).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck)
    (f : (Pseudofunctor.CoGrothendieck.map
        ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)).obj x ⟶
      (Pseudofunctor.CoGrothendieck.map
        ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q)).obj y)
    (hf : (Over.forget S).IsHomLift (𝟙 V) f.base) :
    ∃! ψ : Inc(P, B).obj x ⟶ Inc(P, B).obj y,
      (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ) ∧
        Fgt(P, K).map (labelledArrowMap q ψ) = Fgt(P, K).map (Inc(P, Drop(P, K)).map f) := by
  obtain ⟨U, a⟩ := x
  obtain ⟨U', b⟩ := y
  obtain ⟨e, he⟩ := over_eq_of_vertical (a := U) (b := U') f.base hf
  subst e
  have hU : (Over.forget S).IsHomLift (𝟙 V) (𝟙 U) := by
    have h := hf
    rw [he] at h
    exact h
  have iff : ∀ ψ : Inc(P, B).obj ⟨U, a⟩ ⟶ Inc(P, B).obj ⟨U, b⟩,
      (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ) ↔ labelledArrowBase ψ = 𝟙 U := fun ψ =>
    ⟨fun h => over_vertical_unique _ _ h hU, fun h => by rw [h]; exact hU⟩
  obtain ⟨ψ, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_labelledArrow q (bij U a b) f he
  exact ⟨ψ, ⟨(iff ψ).mpr h₁, h₂⟩, fun ψ' h => h₃ ψ' ⟨(iff ψ').mp h.1, h.2⟩⟩

private theorem conj_eq_iff {T : Type*} [Category* T] {a b a' b' : T} (p : a ⟶ a') (p' : a' ⟶ a)
    (s : b' ⟶ b) (s' : b ⟶ b') (h₁ : p ≫ p' = 𝟙 _) (h₂ : p' ≫ p = 𝟙 _) (h₃ : s ≫ s' = 𝟙 _)
    (h₄ : s' ≫ s = 𝟙 _) (m : a' ⟶ b') (f : a ⟶ b) : p ≫ m ≫ s = f ↔ m = p' ≫ f ≫ s' := by
  constructor
  · rintro rfl
    simp only [Category.assoc, h₃, Category.comp_id, reassoc_of% h₂]
  · rintro rfl
    simp only [Category.assoc, h₄, Category.comp_id, reassoc_of% h₁]

/-- An arrow which lifts an identity is mapped to an identification of equal objects. -/
private theorem exists_map_eq_eqToHom {T T' : Type*} [Category* T] [Category* T'] {p : T ⥤ T'} {a b : T}
    {φ : a ⟶ b} {R : T'} (h : p.IsHomLift (𝟙 R) φ) : ∃ e : p.obj a = p.obj b, p.map φ = eqToHom e :=
  ⟨(IsHomLift.domain_eq p (𝟙 R) φ).trans (IsHomLift.codomain_eq p (𝟙 R) φ).symm, by
    rw [IsHomLift.fac' p (𝟙 R) φ, Category.id_comp, eqToHom_trans]⟩

/-- The comparison of a quotient map with its transformation lies over the identity of the test. -/
private theorem comparison_vertical {q : B ⟶ Drop(P, K)} {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))}
    (e : Cmp(P, q; t))
    (v : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    {V : C} (x : (Ext(P, B)).obj ⟨op V⟩) :
    (Over.forget S).IsHomLift (𝟙 V) (e.hom.app ⟨V, x⟩).base ∧
      (Over.forget S).IsHomLift (𝟙 V) (e.inv.app ⟨V, x⟩).base := by
  obtain ⟨h₀, h₁⟩ : ∃ h₀ : ((sliceExtensionTotalComparison ((P).singleObjSection.toFunctor.toPseudofunctor.comp
        Drop(P, K))).obj ⟨V, F(t, V; x)⟩).base =
      ((sliceExtensionTotalComparison ((P).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj
        ⟨V, x⟩).base, (e.hom.app ⟨V, x⟩).base = eqToHom h₀ := exists_map_eq_eqToHom (v ⟨V, x⟩)
  have h₂ : (e.hom.app ⟨V, x⟩).base ≫ (e.inv.app ⟨V, x⟩).base = 𝟙 _ :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base (e.hom_inv_id_app ⟨V, x⟩)
  have h₃ : (e.inv.app ⟨V, x⟩).base = eqToHom h₀.symm := by
    rw [h₁] at h₂
    refine (cancel_epi (eqToHom h₀)).mp (h₂.trans ?_)
    exact (eqToHom_trans h₀ h₀.symm).symm
  exact ⟨over_vertical_of_eqToHom _ (F(t, V; x)).2 h₀ h₁,
    over_vertical_of_eqToHom _ x.2 h₀.symm h₃⟩

/-- Let `t` be a quotient map given by `q`. Every arrow over the identity of `V` between the images of two
points under `t` is the image without labels of exactly one labelled arrow over the identity of `V`. -/
theorem existsUnique_labelFreeImage_eq (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))}
    (e : Cmp(P, q; t))
    (v : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (bij : Bij(P, B, K; q)) {V : C} (x y : (Ext(P, B)).obj ⟨op V⟩)
    (f : (sliceExtensionTotalComparison ((P).singleObjSection.toFunctor.toPseudofunctor.comp
        Drop(P, K))).obj ⟨V, F(t, V; x)⟩ ⟶ (sliceExtensionTotalComparison _).obj ⟨V, F(t, V; y)⟩)
    (hf : (Over.forget S).IsHomLift (𝟙 V) f.base) :
    ∃! ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, x⟩) ⟶
        Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩),
      (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ) ∧
        labelFreeImage q e ψ = Fgt(P, K).map (Inc(P, Drop(P, K)).map f) := by
  let I := Inc(P, Drop(P, K)) ⋙ Fgt(P, K)
  let f' := e.inv.app ⟨V, x⟩ ≫ f ≫ e.hom.app ⟨V, y⟩
  have hf' : (Over.forget S).IsHomLift (𝟙 V) f'.base :=
    over_vertical_comp _ _ (comparison_vertical e v x).2
      (over_vertical_comp _ _ hf (comparison_vertical e v y).1)
  have inv₁ : ∀ z, I.map (e.hom.app z) ≫ I.map (e.inv.app z) = 𝟙 _ := fun z =>
    (I.map_comp _ _).symm.trans ((congrArg I.map (e.hom_inv_id_app z)).trans (I.map_id _))
  have inv₂ : ∀ z, I.map (e.inv.app z) ≫ I.map (e.hom.app z) = 𝟙 _ := fun z =>
    (I.map_comp _ _).symm.trans ((congrArg I.map (e.inv_hom_id_app z)).trans (I.map_id _))
  have key : ∀ ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, x⟩) ⟶
      Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩),
      labelFreeImage q e ψ = I.map f ↔ Fgt(P, K).map (labelledArrowMap q ψ) = I.map f' := by
    intro ψ
    have h₁ : labelFreeImage q e ψ = I.map (e.hom.app ⟨V, x⟩) ≫
        Fgt(P, K).map (labelledArrowMap q ψ) ≫ I.map (e.inv.app ⟨V, y⟩) :=
      (labelFreeImage_eq q e ψ).trans ((Fgt(P, K).map_comp _ _).trans
        (congrArg (fun k => _ ≫ k) (Fgt(P, K).map_comp _ _)))
    have h₂ : I.map f' = I.map (e.inv.app ⟨V, x⟩) ≫ I.map f ≫ I.map (e.hom.app ⟨V, y⟩) :=
      (I.map_comp _ _).trans (congrArg (fun k => _ ≫ k) (I.map_comp _ _))
    rw [h₁, h₂]
    exact conj_eq_iff _ _ _ _ (inv₁ _) (inv₂ _) (inv₂ _) (inv₁ _) _ _
  obtain ⟨ψ, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_labelledArrow_vertical q bij _ _ f' hf'
  exact ⟨ψ, ⟨h₁, (key ψ).mpr h₂⟩, fun ψ' h => h₃ ψ' ⟨h.1, (key ψ').mp h.2⟩⟩

end HodgeAtoms.Stack
