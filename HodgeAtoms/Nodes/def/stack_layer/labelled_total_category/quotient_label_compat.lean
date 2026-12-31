module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.label_free_image

/-!
# The label cells of an equivariant map of quotients are compatible
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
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

private theorem label_compat_aux {T : Type*} [Category* T] {a b c d c' d' : T} {L : a ⟶ b} {κ₂ : b ⟶ c}
    {c₂ : c ⟶ d'} {X : d' ⟶ d} {κ₁ : a ⟶ c'} {h : c' ⟶ d} {M : d ⟶ d'} {Y : c ⟶ c'} {Z : b ⟶ a}
    (h₁ : c₂ ≫ X = Y ≫ h) (h₂ : κ₂ ≫ Y = Z ≫ κ₁) (h₃ : L ≫ Z = 𝟙 _) (h₄ : X ≫ M = 𝟙 _) :
    L ≫ κ₂ ≫ c₂ = κ₁ ≫ h ≫ M := by
  have h₅ : c₂ = Y ≫ h ≫ M := by
    rw [← Category.assoc, ← h₁, Category.assoc, h₄, Category.comp_id]
  rw [h₅, reassoc_of% h₂, reassoc_of% h₃]

/-- The image of the translation is also inverse to the label cell on the other side. -/
theorem IsQuotientLabelCell.conjugateArrow_comp_cell {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr) {m : pr ≫ t ≅ act ≫ t}
    (hm : IsQuotientLabelCell q e tr m) (V : C) (z : W.obj ⟨op V⟩) :
    Fgt(P, K).map (conjugateArrow q e (tr.hom.app ⟨V, z⟩)) ≫
      Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) m V z) = 𝟙 _ := by
  obtain ⟨θ, hθ⟩ := exists_natIso_cellTotal Inc(P, Drop(P, K)) m
  let τ := (Functor.isoWhiskerRight θ Fgt(P, K)).app ⟨V, z⟩
  have hτ : τ.hom = Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) m V z) :=
    congrArg Fgt(P, K).map (hθ V z)
  have h := ((Fgt(P, K).map_comp _ _).symm.trans ((isQuotientLabelCell_iff q e tr m).1 hm V z))
  rw [← hτ] at h ⊢
  have h' : Fgt(P, K).map (conjugateArrow q e (tr.hom.app ⟨V, z⟩)) = τ.inv :=
    (Iso.eq_inv_comp τ).2 h |>.trans (Category.comp_id _)
  exact (congrArg (fun k => k ≫ τ.hom) h').trans τ.inv_hom_id

/-- The image of the translation under a map which forgets labels is inverse to the image of the label
cell. -/
theorem IsQuotientLabelCell.labelFreeImage_comp_eq_id {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    (φ : Drop(P, K) ⟶ Drop(P, K')) {f : Ext(P, Drop(P, K)) ⟶ Ext(P, Drop(P, K'))} (eᵩ : Cmp(P, φ; f))
    (drop : ∀ (V : C) (y : (Ext(P, Drop(P, K))).obj ⟨op V⟩)
      (ψ : Inc(P, Drop(P, K)).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
        Inc(P, Drop(P, K)).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩)),
      Fgt(P, K).map ψ = 𝟙 _ → Fgt(P, K').map (labelledArrowMap φ ψ) = 𝟙 _)
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr) {l : pr ≫ t ≅ act ≫ t}
    (hl : IsQuotientLabelCell q e tr l) (V : C) (z : W.obj ⟨op V⟩) :
    labelFreeImage φ eᵩ (y := F(t, V; F(pr, V; z))) (y' := F(t, V; F(act, V; z)))
        (cellTotal Inc(P, Drop(P, K)) l V z) ≫
      labelFreeImage φ eᵩ (y := F(t, V; F(act, V; z))) (y' := F(t, V; F(pr, V; z)))
        (conjugateArrow q e (tr.hom.app ⟨V, z⟩)) = 𝟙 _ := by
  let R := Fgt(P, K')
  let l₀ := cellTotal Inc(P, Drop(P, K)) l V z
  have hd := drop V _ (l₀ ≫ conjugateArrow q e (tr.hom.app ⟨V, z⟩))
    ((isQuotientLabelCell_iff q e tr l).1 hl V z)
  refine (labelFreeImage_comp φ eᵩ _ _).trans ((labelFreeImage_eq φ eᵩ _).trans ?_)
  refine (R.map_comp _ _).trans ((congrArg (fun k => _ ≫ k) ((R.map_comp _ _).trans
    ((congrArg (fun k => k ≫ _) hd).trans (Category.id_comp _)))).trans ?_)
  refine (R.map_comp _ _).symm.trans ((congrArg R.map ?_).trans (R.map_id _))
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ (eᵩ.hom_inv_id_app _)).trans
    (CategoryTheory.Functor.map_id _ _))

/-- The image of the equivariance identity in the quotient of the target. -/
theorem labelFreeImage_equivarianceCell {B B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : B ⟶ B') {i : Ext(P, B) ⟶ Ext(P, B')} (eᵢ : Cmp(P, α; i))
    (q' : B' ⟶ Drop(P, K')) {t' : Ext(P, B') ⟶ Ext(P, Drop(P, K'))} (e' : Cmp(P, q'; t'))
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    {act' pr' : W' ⟶ Ext(P, B')} {j : W ⟶ W'} (H : pr ≫ i ≅ j ≫ pr')
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)
    (tr' : totalAfter Inc(P, B') act' ≅ totalAfter Inc(P, B') pr')
    (c : act ≫ i ≅ j ≫ act') (V : C) (z : W.obj ⟨op V⟩)
    (hc : EquivarianceCellIdentityAt α eᵢ H tr tr' c V z) :
    labelFreeImage q' e' (y := F(i, V; F(act, V; z))) (y' := F(act', V; F(j, V; z)))
        (cellTotal Inc(P, B') c V z) ≫
      labelFreeImage q' e' (y := F(act', V; F(j, V; z))) (y' := F(pr', V; F(j, V; z)))
        (tr'.hom.app ⟨V, F(j, V; z)⟩) =
    labelFreeImage q' e' (y := F(i, V; F(act, V; z))) (y' := F(i, V; F(pr, V; z)))
        (conjugateArrow α eᵢ (tr.hom.app ⟨V, z⟩)) ≫
      labelFreeImage q' e' (y := F(i, V; F(pr, V; z))) (y' := F(pr', V; F(j, V; z)))
        (cellTotal Inc(P, B') H V z) := by
  have h₄ : cellTotal Inc(P, B') c V z ≫ tr'.hom.app ⟨V, F(j, V; z)⟩ =
      conjugateArrow α eᵢ (tr.hom.app ⟨V, z⟩) ≫ cellTotal Inc(P, B') H V z :=
    hc.trans ((Category.assoc _ _ _).trans
      (congrArg (fun k => _ ≫ k) (Category.assoc _ _ _))).symm
  exact (labelFreeImage_comp q' e' _ _).trans ((congrArg (labelFreeImage q' e') h₄).trans
    (labelFreeImage_comp q' e' _ _).symm)

/-- Let `α` be an equivariant map over `i`, let `t` and `t'` be quotient maps of its source and target,
and let `f` be a map of the quotients which forgets labels. If a cell `κ` from `t ≫ f` to `i ≫ t'` is
natural for labelled arrows, then it carries the label cell of `t` and the equivariance cell of `α` to
the label cell of `t'`. -/
theorem IsQuotientLabelCell.equivariance_compat
    {B B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : B ⟶ B') {i : Ext(P, B) ⟶ Ext(P, B')} (eᵢ : Cmp(P, α; i))
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    (q' : B' ⟶ Drop(P, K')) {t' : Ext(P, B') ⟶ Ext(P, Drop(P, K'))} (e' : Cmp(P, q'; t'))
    (φ : Drop(P, K) ⟶ Drop(P, K')) {f : Ext(P, Drop(P, K)) ⟶ Ext(P, Drop(P, K'))} (eᵩ : Cmp(P, φ; f))
    (drop : ∀ (V : C) (y : (Ext(P, Drop(P, K))).obj ⟨op V⟩)
      (ψ : Inc(P, Drop(P, K)).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
        Inc(P, Drop(P, K)).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩)),
      Fgt(P, K).map ψ = 𝟙 _ → Fgt(P, K').map (labelledArrowMap φ ψ) = 𝟙 _)
    (κ : t ≫ f ≅ i ≫ t')
    (natural : ∀ (V : C) (y y' : (Ext(P, B)).obj ⟨op V⟩)
      (ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
        Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩)),
      cellTotal Inc(P, Drop(P, K')) κ V y ≫
          conjugateArrow q' e' (y := (i.app ⟨op V⟩).toFunctor.obj y)
            (y' := (i.app ⟨op V⟩).toFunctor.obj y') (conjugateArrow α eᵢ ψ) =
        conjugateArrow φ eᵩ (y := (t.app ⟨op V⟩).toFunctor.obj y)
            (y' := (t.app ⟨op V⟩).toFunctor.obj y') (conjugateArrow q e ψ) ≫
          cellTotal Inc(P, Drop(P, K')) κ V y')
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    {act' pr' : W' ⟶ Ext(P, B')} {j : W ⟶ W'} (H : pr ≫ i ≅ j ≫ pr')
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)
    (tr' : totalAfter Inc(P, B') act' ≅ totalAfter Inc(P, B') pr')
    (c : act ≫ i ≅ j ≫ act') (V : C) (z : W.obj ⟨op V⟩)
    (hc : EquivarianceCellIdentityAt α eᵢ H tr tr' c V z)
    (l : pr ≫ t ≅ act ≫ t) (hl : IsQuotientLabelCell q e tr l)
    (m : pr' ≫ t' ≅ act' ≫ t') (hm : IsQuotientLabelCell q' e' tr' m) :
    labelFreeImage φ eᵩ (y := F(t, V; F(pr, V; z))) (y' := F(t, V; F(act, V; z)))
        (cellTotal Inc(P, Drop(P, K)) l V z) ≫
      (show Pt(P, K', V; F(f, V; F(t, V; F(act, V; z)))) ⟶ Pt(P, K', V; F(t', V; F(i, V; F(act, V; z))))
        from labelFreeCell κ V F(act, V; z)) ≫
      labelFreeImage q' e' (y := F(i, V; F(act, V; z))) (y' := F(act', V; F(j, V; z)))
        (cellTotal Inc(P, B') c V z) =
    (show Pt(P, K', V; F(f, V; F(t, V; F(pr, V; z)))) ⟶ Pt(P, K', V; F(t', V; F(i, V; F(pr, V; z))))
        from labelFreeCell κ V F(pr, V; z)) ≫
      labelFreeImage q' e' (y := F(i, V; F(pr, V; z))) (y' := F(pr', V; F(j, V; z)))
        (cellTotal Inc(P, B') H V z) ≫
      (show Pt(P, K', V; F(t', V; F(pr', V; F(j, V; z)))) ⟶ Pt(P, K', V; F(t', V; F(act', V; F(j, V; z))))
        from labelFreeCell m V F(j, V; z)) := by
  refine label_compat_aux (labelFreeImage_equivarianceCell α eᵢ q' e' H tr tr' c V z hc) ?_
    (hl.labelFreeImage_comp_eq_id q e φ eᵩ drop tr V z)
    ((congrArg₂ (fun k l => k ≫ l) (labelFreeImage_eq q' e' _) (labelFreeCell_eq m V _)).trans
      (hm.conjugateArrow_comp_cell q' e' tr' V F(j, V; z)))
  exact labelFreeCell_comp_labelFreeImage φ eᵩ q' e' κ _ _ (natural V F(act, V; z) F(pr, V; z)
    (tr.hom.app ⟨V, z⟩))

end HodgeAtoms.Stack
