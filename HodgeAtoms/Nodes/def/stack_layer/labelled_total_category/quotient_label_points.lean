module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.label_free_image
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.points_of_labels
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_arrow_lift
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# The points of the square of a quotient map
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
local notation "Pt(" P ", " K' ", " V "; " y ")" =>
  Functor.obj Fgt(P, K') (Functor.obj Inc(P, Drop(P, K'))
    (Functor.obj (sliceExtensionTotalComparison _) ⟨V, y⟩))
local notation "F(" a ", " V "; " y ")" =>
  (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.obj y

local notation "Mp(" a ", " V "; " k ")" => (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.map k
local notation "Cp(" m ", " V "; " z ")" => ((m).hom.as.app ⟨op V⟩).toNatTrans.app z
local notation "At(" m ", " V "; " z ")" =>
  (Pseudofunctor.CoGrothendieck.ι _ V).map (((m).hom.as.app ⟨op V⟩).toNatTrans.app z)
/-- The arrow without labels given by an arrow of a fibre. -/
local notation "Tot(" P ", " K ", " V "; " x ")" =>
  Fgt(P, K).map (Inc(P, Drop(P, K)).map ((sliceExtensionTotalComparison _).map
    ((Pseudofunctor.CoGrothendieck.ι _ V).map x)))

/-- The labelled object of a point. -/
local notation "Ob(" P ", " B ", " V "; " y ")" =>
  Functor.obj Inc(P, B) (Functor.obj (sliceExtensionTotalComparison _) ⟨V, y⟩)
/-- The labelled arrow without label given by an arrow of a fibre. -/
local notation "Ar(" P ", " B ", " V "; " k ")" => Inc(P, B).map ((sliceExtensionTotalComparison _).map
  ((Pseudofunctor.CoGrothendieck.ι _ V).map k))
/-- The arrows between the images of points under `q` are given by exactly one label and arrow. -/
local notation "Bij(" P ", " B ", " K "; " q ")" => ∀ (U : Over S)
    (x y : (B).obj ⟨(P).singleObjSection.toFunctor.obj (op U)⟩),
  Function.Bijective (fun v : Σ g : (P).obj (op U),
      x ⟶ ((B).map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
    (show ((q).app ⟨(P).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj x ⟶
        ((q).app ⟨(P).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj y from
      ((q).app ⟨(P).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.map v.2 ≫
        ((q).naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
          ((K).mapId ⟨op U⟩).hom.toNatTrans.app
            (((q).app ⟨(P).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj y)))

/-- An arrow of a fibre lies over the identity after forgetting that it is in the fibre. -/
theorem fibre_arrow_base_vertical {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {V : C}
    {x y : (sliceExtension Z).obj ⟨op V⟩} (k : x ⟶ y) :
    (Over.forget S).IsHomLift (𝟙 V) ((sliceExtensionTotalComparison Z).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map k)).base := by
  have h : (sliceExtensionTotalComparison Z).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map k) = k.1 :=
    sliceExtensionTotalComparison_map_vertical Z k
  have h' := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
  exact h' ▸ totalProj_vertical_base k.1 k.2

/-- A composite of labelled arrows over the identity lies over the identity. -/
private theorem vertical_labelledArrowBase_comp {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {V : C}
    {x y z : (Ext(P, B)).obj ⟨op V⟩} (ψ : Ob(P, B, V; x) ⟶ Ob(P, B, V; y))
    (ψ' : Ob(P, B, V; y) ⟶ Ob(P, B, V; z)) (h : (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ))
    (h' : (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ')) :
    (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase (ψ ≫ ψ')) := by
  have := over_vertical_comp _ _ h h'
  rw [← labelledArrowBase_comp] at this
  exact this

/-- A labelled arrow without label given by an arrow of a fibre lies over the identity. -/
private theorem vertical_labelledArrowBase_map {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {V : C}
    {x y : (Ext(P, B)).obj ⟨op V⟩} (k : x ⟶ y) :
    (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase (Ar(P, B, V; k))) := by
  have := fibre_arrow_base_vertical k
  rw [← labelledArrowBase_map] at this
  exact this

/-- A translation is natural for the arrows of a fibre. -/
theorem translation_naturality_fibre {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr) (V : C) {z z' : W.obj ⟨op V⟩}
    (f : z ⟶ z') :
    Ar(P, B, V; Mp(act, V; f)) ≫
        (show Ob(P, B, V; F(act, V; z')) ⟶ Ob(P, B, V; F(pr, V; z')) from tr.hom.app ⟨V, z'⟩) =
      (show Ob(P, B, V; F(act, V; z)) ⟶ Ob(P, B, V; F(pr, V; z)) from tr.hom.app ⟨V, z⟩) ≫
        Ar(P, B, V; Mp(pr, V; f)) := by
  have ha := congrArg (fun k => Inc(P, B).map ((sliceExtensionTotalComparison _).map k))
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι act V f)
  have hp := congrArg (fun k => Inc(P, B).map ((sliceExtensionTotalComparison _).map k))
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι pr V f)
  exact (congrArg (fun k => k ≫ tr.hom.app ⟨V, z'⟩) ha).symm.trans
    ((tr.hom.naturality ((Pseudofunctor.CoGrothendieck.ι W V).map f)).trans
      (congrArg (fun k => tr.hom.app ⟨V, z⟩ ≫ k) hp))

/-- An equality `k' ≫ l' = 𝟙` holds for arrows equal to `k'` and `l'` between equal objects. -/
private theorem comp_eq_id_of_heq {T : Type*} [Category* T] {a b a' b' : T} (k' : a' ⟶ b') (l' : b' ⟶ a')
    (h : k' ≫ l' = 𝟙 a') (ea : a' = a) (eb : b' = b) (k : a ⟶ b) (l : b ⟶ a) (hk : HEq k' k)
    (hl : HEq l' l) : k ≫ l = 𝟙 a := by
  subst ea eb
  cases hk
  cases hl
  exact h

/-- The lifting conditions of `exists_points_of_labels`, for functors given by their maps on objects and
arrows. -/
private theorem exists_points_of_labels_maps {𝔅 𝔎 W ℒ 𝒯 : Type*} [Category* 𝔅] [Category* 𝔎] [Category* W]
    [Category* ℒ] [Category* 𝒯] (T : 𝔅 ⥤ 𝔎) (pr act : W ⥤ 𝔅)
    (m : ∀ z, T.obj (pr.obj z) ⟶ T.obj (act.obj z)) (iso : ∀ z, IsIso (m z))
    (I : 𝔅 ⥤ ℒ) (fI : I.Faithful) (Io : 𝔅 → ℒ) (Im : ∀ x y : 𝔅, (x ⟶ y) → (Io x ⟶ Io y))
    (hIo : ∀ x, I.obj x = Io x) (hIm : ∀ (x y : 𝔅) (k : x ⟶ y), HEq (I.map k) (Im x y k))
    (Q : 𝔎 ⥤ 𝒯) (fQ : Q.Faithful) (Qo : 𝔎 → 𝒯) (Qm : ∀ x y : 𝔎, (x ⟶ y) → (Qo x ⟶ Qo y))
    (hQo : ∀ x, Q.obj x = Qo x) (hQm : ∀ (x y : 𝔎) (k : x ⟶ y), HEq (Q.map k) (Qm x y k))
    (Λ : ∀ x y : 𝔅, (Io x ⟶ Io y) → (Qo (T.obj x) ⟶ Qo (T.obj y)))
    (Λ_comp : ∀ (x y z : 𝔅) (ψ : Io x ⟶ Io y) (ψ' : Io y ⟶ Io z), Λ x y ψ ≫ Λ y z ψ' = Λ x z (ψ ≫ ψ'))
    (Λ_map : ∀ (x y : 𝔅) (k : x ⟶ y), Λ x y (Im x y k) = Qm _ _ (T.map k))
    (vert : ∀ x y : 𝔅, (Io x ⟶ Io y) → Prop)
    (vert_comp : ∀ (x y z : 𝔅) (ψ : Io x ⟶ Io y) (ψ' : Io y ⟶ Io z),
      vert x y ψ → vert y z ψ' → vert x z (ψ ≫ ψ'))
    (vert_map : ∀ (x y : 𝔅) (k : x ⟶ y), vert x y (Im x y k))
    (lift : ∀ (x y : 𝔅) (θ : T.obj x ⟶ T.obj y), ∃! ψ, vert x y ψ ∧ Λ x y ψ = Qm _ _ θ)
    (tr : ∀ z, Io (act.obj z) ⟶ Io (pr.obj z)) (mono : ∀ z, Mono (tr z))
    (tr_vert : ∀ z, vert _ _ (tr z))
    (tr_nat : ∀ (z z' : W) (f : z ⟶ z'),
      Im _ _ (act.map f) ≫ tr z' = tr z ≫ Im _ _ (pr.map f))
    (hm : ∀ z, Qm _ _ (m z) ≫ Λ _ _ (tr z) = 𝟙 _)
    (L₁ : ∀ (x y : 𝔅) (ψ : Io x ⟶ Io y), vert x y ψ →
      ∃ (z : W) (f : pr.obj z ⟶ x) (k : act.obj z ⟶ y), tr z ≫ Im _ _ f ≫ ψ = Im _ _ k)
    (L₂ : ∀ (z z' : W) (a : pr.obj z ⟶ pr.obj z') (b : act.obj z ⟶ act.obj z'),
      tr z ≫ Im _ _ a = Im _ _ b ≫ tr z' → ∃ f : z ⟶ z', pr.map f = a) :
    (∀ (x y : W) (a : pr.obj x ⟶ pr.obj y) (b : act.obj x ⟶ act.obj y),
      T.map a ≫ m y = m x ≫ T.map b → ∃ f : x ⟶ y, pr.map f = a ∧ act.map f = b) ∧
    (∀ (a b : 𝔅) (θ : T.obj a ⟶ T.obj b), ∃ (x : W) (f : pr.obj x ⟶ a) (g : act.obj x ⟶ b),
      T.map f ≫ θ = m x ≫ T.map g) := by
  obtain rfl : (fun x => I.obj x) = Io := funext hIo
  obtain rfl : (fun x y k => I.map k) = Im :=
    funext fun x => funext fun y => funext fun k => eq_of_heq (hIm x y k)
  obtain rfl : (fun x => Q.obj x) = Qo := funext hQo
  obtain rfl : (fun x y k => Q.map k) = Qm :=
    funext fun x => funext fun y => funext fun k => eq_of_heq (hQm x y k)
  exact exists_points_of_labels T pr act m I Q Λ Λ_comp Λ_map vert vert_comp vert_map lift tr tr_vert
    tr_nat hm L₁ L₂

/-- The image without labels of an arrow of a fibre is the image under the quotient map. -/
theorem labelFreeImage_fibre_map {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t)) (V : C)
    {x y : (Ext(P, B)).obj ⟨op V⟩} (k : x ⟶ y) :
    labelFreeImage q e (y := x) (y' := y) (Ar(P, B, V; k)) = Tot(P, K, V; Mp(t, V; k)) :=
  (labelFreeImage_map q e _).trans (congrArg (fun k => Fgt(P, K).map (Inc(P, Drop(P, K)).map
    ((sliceExtensionTotalComparison _).map k)))
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t V k))

/-- The label cell of a quotient map is inverse to the image of the translation. -/
theorem IsQuotientLabelCell.fibre_comp {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)
    (m : pr ≫ t ≅ act ≫ t) (hm : IsQuotientLabelCell q e tr m) (V : C) (z : W.obj ⟨op V⟩) :
    @CategoryStruct.comp _ _ Pt(P, K, V; F(t, V; F(pr, V; z)))
      Pt(P, K, V; F(t, V; F(act, V; z))) Pt(P, K, V; F(t, V; F(pr, V; z)))
      Tot(P, K, V; (show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(m, V; z)))
      (labelFreeImage q e (y := F(act, V; z)) (y' := F(pr, V; z))
        (show Ob(P, B, V; F(act, V; z)) ⟶ Ob(P, B, V; F(pr, V; z)) from tr.hom.app ⟨V, z⟩)) =
      𝟙 Pt(P, K, V; F(t, V; F(pr, V; z))) := by
  have h := (Fgt(P, K).map_comp _ _).symm.trans ((isQuotientLabelCell_iff q e tr m).mp hm V z)
  have h₁ := congrArg Fgt(P, K).map (cellTotal_eq_map_ι Inc(P, Drop(P, K)) m V z)
  exact comp_eq_id_of_heq _ _ h rfl rfl _ _ (heq_of_eq h₁) (heq_of_eq (labelFreeImage_eq q e _).symm)

/-- The two lifting conditions for functors to a fibre of the extension, from the lifting conditions for
labelled arrows. -/
private theorem exists_fibre_points {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    (v : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (bij : Bij(P, B, K; q)) (V : C) {𝒲 : Type*} [Category* 𝒲]
    (act' pr' : 𝒲 ⥤ (Ext(P, B)).obj ⟨op V⟩)
    (m : ∀ z, F(t, V; pr'.obj z) ⟶ F(t, V; act'.obj z)) (iso : ∀ z, IsIso (m z))
    (tr : ∀ z, Ob(P, B, V; act'.obj z) ⟶ Ob(P, B, V; pr'.obj z)) (mono : ∀ z, Mono (tr z))
    (vert : ∀ z, (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase
      (x := (sliceExtensionTotalComparison _).obj ⟨V, act'.obj z⟩)
      (y := (sliceExtensionTotalComparison _).obj ⟨V, pr'.obj z⟩) (tr z)))
    (tr_nat : ∀ (z z' : 𝒲) (f : z ⟶ z'),
      Ar(P, B, V; act'.map f) ≫ tr z' = tr z ≫ Ar(P, B, V; pr'.map f))
    (hm : ∀ z, @CategoryStruct.comp _ _ Pt(P, K, V; F(t, V; pr'.obj z)) Pt(P, K, V; F(t, V; act'.obj z))
      Pt(P, K, V; F(t, V; pr'.obj z)) Tot(P, K, V; m z)
      (labelFreeImage q e (y := act'.obj z) (y' := pr'.obj z) (tr z)) = 𝟙 _)
    (L₁ : ∀ (x y : (Ext(P, B)).obj ⟨op V⟩) (ψ : Ob(P, B, V; x) ⟶ Ob(P, B, V; y)),
      (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ) →
      ∃ (z : 𝒲) (f : pr'.obj z ⟶ x) (k : act'.obj z ⟶ y),
        tr z ≫ Ar(P, B, V; f) ≫ ψ = Ar(P, B, V; k))
    (L₂ : ∀ (z z' : 𝒲) (a : pr'.obj z ⟶ pr'.obj z') (b : act'.obj z ⟶ act'.obj z'),
      tr z ≫ Ar(P, B, V; a) = Ar(P, B, V; b) ≫ tr z' → ∃ f : z ⟶ z', pr'.map f = a) :
    (∀ (x y : 𝒲) (a : pr'.obj x ⟶ pr'.obj y) (b : act'.obj x ⟶ act'.obj y),
      Mp(t, V; a) ≫ m y = m x ≫ Mp(t, V; b) → ∃ f : x ⟶ y, pr'.map f = a ∧ act'.map f = b) ∧
    (∀ (a b : (Ext(P, B)).obj ⟨op V⟩) (θ : F(t, V; a) ⟶ F(t, V; b)),
      ∃ (x : 𝒲) (f : pr'.obj x ⟶ a) (g : act'.obj x ⟶ b),
        Mp(t, V; f) ≫ θ = m x ≫ Mp(t, V; g)) := by
  have i₁ : (Pseudofunctor.CoGrothendieck.ι Ext(P, B) V).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful V
  have i₂ : (Pseudofunctor.CoGrothendieck.ι Ext(P, Drop(P, K)) V).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful V
  have i₃ := sliceExtensionTotalComparison_isEquivalence
    ((P).singleObjSection.toFunctor.toPseudofunctor.comp B)
  have i₄ := sliceExtensionTotalComparison_isEquivalence
    ((P).singleObjSection.toFunctor.toPseudofunctor.comp Drop(P, K))
  have i₅ : (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).Faithful := labelledTotalForget_inclusion_faithful
  have i₆ : Inc(P, B).Faithful := inferInstance
  have fI : (Pseudofunctor.CoGrothendieck.ι Ext(P, B) V ⋙ sliceExtensionTotalComparison _ ⋙
      Inc(P, B)).Faithful := inferInstance
  have fQ : (Pseudofunctor.CoGrothendieck.ι Ext(P, Drop(P, K)) V ⋙ sliceExtensionTotalComparison _ ⋙
      Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).Faithful := inferInstance
  exact exists_points_of_labels_maps (t.app ⟨op V⟩).toFunctor pr'
    act'
    m iso
    (Pseudofunctor.CoGrothendieck.ι Ext(P, B) V ⋙ sliceExtensionTotalComparison _ ⋙ Inc(P, B)) fI
    (fun x => Ob(P, B, V; x)) (fun x y k => Ar(P, B, V; k)) (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    (Pseudofunctor.CoGrothendieck.ι Ext(P, Drop(P, K)) V ⋙ sliceExtensionTotalComparison _ ⋙
      Inc(P, Drop(P, K)) ⋙ Fgt(P, K)) fQ
    (fun x => Pt(P, K, V; x)) (fun x y k => Tot(P, K, V; k)) (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    (fun x y ψ => labelFreeImage q e (y := x) (y' := y) ψ)
    (fun x y z ψ ψ' => labelFreeImage_comp q e ψ ψ')
    (fun x y k => labelFreeImage_fibre_map q e V k)
    (fun x y ψ => (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase
      (x := (sliceExtensionTotalComparison _).obj ⟨V, x⟩)
      (y := (sliceExtensionTotalComparison _).obj ⟨V, y⟩) ψ))
    (fun x y z ψ ψ' h h' => vertical_labelledArrowBase_comp ψ ψ' h h')
    (fun x y k => vertical_labelledArrowBase_map k)
    (fun x y θ => existsUnique_labelFreeImage_eq q e v bij x y _ (fibre_arrow_base_vertical θ))
    tr mono vert tr_nat hm L₁ L₂

/-- Let `t` be a quotient map given by `q`, for which the arrows between the images of two points are given
by exactly one label and arrow. If the translation `act ⟶ pr` gives all labels, then in each fibre the
square of `t` with `pr` and `act` satisfies the two lifting conditions of a fibre product. -/
theorem IsQuotientLabelCell.exists_points {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    (v : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (bij : Bij(P, B, K; q))
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)
    (m : pr ≫ t ≅ act ≫ t) (hm : IsQuotientLabelCell q e tr m) (V : C)
    (iso : ∀ z : W.obj ⟨op V⟩, IsIso
      (show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(m, V; z)))
    (vert : ∀ z : W.obj ⟨op V⟩, (Over.forget S).IsHomLift (𝟙 V)
      (labelledArrowBase (x := pointTotal act V z) (y := pointTotal pr V z) (tr.hom.app ⟨V, z⟩)))
    (L₁ : ∀ (x y : (Ext(P, B)).obj ⟨op V⟩) (ψ : Ob(P, B, V; x) ⟶ Ob(P, B, V; y)),
      (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase ψ) →
      ∃ (z : W.obj ⟨op V⟩) (f : F(pr, V; z) ⟶ x) (k : F(act, V; z) ⟶ y),
        (show Ob(P, B, V; F(act, V; z)) ⟶ Ob(P, B, V; F(pr, V; z)) from tr.hom.app ⟨V, z⟩) ≫
          Ar(P, B, V; f) ≫ ψ = Ar(P, B, V; k))
    (L₂ : ∀ (z z' : W.obj ⟨op V⟩) (a : F(pr, V; z) ⟶ F(pr, V; z')) (b : F(act, V; z) ⟶ F(act, V; z')),
      (show Ob(P, B, V; F(act, V; z)) ⟶ Ob(P, B, V; F(pr, V; z)) from tr.hom.app ⟨V, z⟩) ≫
          Ar(P, B, V; a) = Ar(P, B, V; b) ≫
        (show Ob(P, B, V; F(act, V; z')) ⟶ Ob(P, B, V; F(pr, V; z')) from tr.hom.app ⟨V, z'⟩) →
      ∃ f : z ⟶ z', Mp(pr, V; f) = a) :
    (∀ (x y : W.obj ⟨op V⟩) (a : F(pr, V; x) ⟶ F(pr, V; y)) (b : F(act, V; x) ⟶ F(act, V; y)),
      Mp(t, V; a) ≫ (show F(t, V; F(pr, V; y)) ⟶ F(t, V; F(act, V; y)) from Cp(m, V; y)) =
        (show F(t, V; F(pr, V; x)) ⟶ F(t, V; F(act, V; x)) from Cp(m, V; x)) ≫ Mp(t, V; b) →
      ∃ f : x ⟶ y, Mp(pr, V; f) = a ∧ Mp(act, V; f) = b) ∧
    (∀ (a b : (Ext(P, B)).obj ⟨op V⟩) (θ : F(t, V; a) ⟶ F(t, V; b)),
      ∃ (x : W.obj ⟨op V⟩) (f : F(pr, V; x) ⟶ a) (g : F(act, V; x) ⟶ b),
        Mp(t, V; f) ≫ θ =
          (show F(t, V; F(pr, V; x)) ⟶ F(t, V; F(act, V; x)) from Cp(m, V; x)) ≫ Mp(t, V; g)) := by
  exact exists_fibre_points q e v bij V (act.app ⟨op V⟩).toFunctor (pr.app ⟨op V⟩).toFunctor
    (fun z => (show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(m, V; z))) iso
    (fun z => (show Ob(P, B, V; F(act, V; z)) ⟶ Ob(P, B, V; F(pr, V; z)) from tr.hom.app ⟨V, z⟩))
    (fun z => inferInstanceAs (Mono (tr.hom.app ⟨V, z⟩))) vert
    (fun z z' f => translation_naturality_fibre tr V f)
    (fun z => comp_eq_id_of_heq _ _ (hm.fibre_comp q e tr m V z) rfl rfl _ _ HEq.rfl HEq.rfl) L₁ L₂

end HodgeAtoms.Stack
