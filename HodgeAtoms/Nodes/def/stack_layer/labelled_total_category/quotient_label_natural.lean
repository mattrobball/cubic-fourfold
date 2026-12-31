module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.labelled_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# A cell natural for labelled arrows from an isomorphism of equivariant maps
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

private theorem natural_aux {T : Type*} [Category* T]
    {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : T}
    {A : a₀ ⟶ a₁} {B : a₁ ⟶ a₂} {Θ : a₂ ⟶ a₃} {C : a₃ ⟶ a₄} {D : a₄ ⟶ a₅}
    {D' : a₅ ⟶ a₄} {C' : a₄ ⟶ a₃} {M : a₃ ⟶ b₃} {M' : a₂ ⟶ b₂}
    {A₁ : b₀ ⟶ b₁} {B₁ : b₁ ⟶ b₂} {Θ₁ : b₂ ⟶ b₃} {C₁ : b₃ ⟶ b₄} {D₁ : b₄ ⟶ b₅}
    {B' : b₂ ⟶ b₁} {A' : b₁ ⟶ b₀}
    (h₁ : D ≫ D' = 𝟙 _) (h₂ : C ≫ C' = 𝟙 _) (h₃ : Θ ≫ M = M' ≫ Θ₁) (h₄ : A' ≫ A₁ = 𝟙 _)
    (h₅ : B' ≫ B₁ = 𝟙 _) :
    (A ≫ B ≫ Θ ≫ C ≫ D) ≫ D' ≫ (C' ≫ M ≫ C₁) ≫ D₁ =
      (A ≫ (B ≫ M' ≫ B') ≫ A') ≫ A₁ ≫ B₁ ≫ Θ₁ ≫ C₁ ≫ D₁ := by
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄,
    reassoc_of% h₅]

/-- Let `α`, `q`, `q'` and `φ` be equivariant maps over `i`, `t`, `t'` and `f`. An isomorphism
`q ≫ φ ≅ α ≫ q'` gives a cell from `t ≫ f` to `i ≫ t'` which is natural for labelled arrows. -/
theorem exists_cell_natural_of_comp_iso
    {B B₁ B₂ B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    (α : B ⟶ B₂) {i : Ext(P, B) ⟶ Ext(P, B₂)} (eᵢ : Cmp(P, α; i))
    (vᵢ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (eᵢ.hom.app z))
    (q : B ⟶ B₁) {t : Ext(P, B) ⟶ Ext(P, B₁)} (e : Cmp(P, q; t))
    (v : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (q' : B₂ ⟶ B') {t' : Ext(P, B₂) ⟶ Ext(P, B')} (e' : Cmp(P, q'; t'))
    (v' : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e'.hom.app z))
    (φ : B₁ ⟶ B') {f : Ext(P, B₁) ⟶ Ext(P, B')} (eᵩ : Cmp(P, φ; f))
    (vᵩ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (eᵩ.hom.app z))
    (θ : q ≫ φ ≅ α ≫ q') :
    ∃ κ : t ≫ f ≅ i ≫ t', ∀ (V : C) (y y' : (Ext(P, B)).obj ⟨op V⟩)
      (ψ : Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
        Inc(P, B).obj ((sliceExtensionTotalComparison _).obj ⟨V, y'⟩)),
      cellTotal Inc(P, B') κ V y ≫
          conjugateArrow q' e' (y := (i.app ⟨op V⟩).toFunctor.obj y)
            (y' := (i.app ⟨op V⟩).toFunctor.obj y') (conjugateArrow α eᵢ ψ) =
        conjugateArrow φ eᵩ (y := (t.app ⟨op V⟩).toFunctor.obj y)
            (y' := (t.app ⟨op V⟩).toFunctor.obj y') (conjugateArrow q e ψ) ≫
          cellTotal Inc(P, B') κ V y' := by
  let I := Inc(P, B')
  let Jφ := Pseudofunctor.CoGrothendieck.map ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft φ)
  let Jq' := Pseudofunctor.CoGrothendieck.map ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q')
  obtain ⟨N, hN, hNn⟩ := exists_labelled_natIso_of_comp_iso θ
  obtain ⟨θ₁, h₁⟩ := exists_natIso_totalAfter_comp I t f
  obtain ⟨θ₂, h₂⟩ := exists_natIso_totalAfter_comp I i t'
  let s₁ := Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map t) (Functor.isoWhiskerRight eᵩ I)
  let s₂ := Functor.isoWhiskerRight e (Jφ ⋙ I)
  let s₃ := Functor.isoWhiskerLeft (sliceExtensionTotalComparison _) N
  let s₄ := Functor.isoWhiskerRight eᵢ.symm (Jq' ⋙ I)
  let s₅ := Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map i)
    (Functor.isoWhiskerRight e'.symm I)
  let θ' : totalAfter I (t ≫ f) ≅ totalAfter I (i ≫ t') :=
    θ₁ ≪≫ s₁ ≪≫ s₂ ≪≫ s₃ ≪≫ s₄ ≪≫ s₅ ≪≫ θ₂.symm
  have hθ₂ : ∀ y, θ₂.inv.app y = 𝟙 _ := fun y => by
    have h := θ₂.hom_inv_id_app y
    rw [h₂] at h
    exact (Category.id_comp _).symm.trans h
  have hθ : ∀ (V : C) (y : (Ext(P, B)).obj ⟨op V⟩), θ'.hom.app ⟨V, y⟩ =
      I.map (eᵩ.hom.app ⟨V, (t.app ⟨op V⟩).toFunctor.obj y⟩) ≫
        I.map (Jφ.map (e.hom.app ⟨V, y⟩)) ≫
          N.hom.app ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ≫
            I.map (Jq'.map (eᵢ.inv.app ⟨V, y⟩)) ≫
              I.map (e'.inv.app ⟨V, (i.app ⟨op V⟩).toFunctor.obj y⟩) := by
    intro V y
    refine (congrArg₂ (fun k l => k ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ l) (h₁ ⟨V, y⟩) (hθ₂ ⟨V, y⟩)).trans ?_
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun k => _ ≫ _ ≫ _ ≫ _ ≫ k) (Category.comp_id _)
  obtain ⟨κ, hκ⟩ := exists_cell_of_label_one θ' (fun V y => by
    obtain ⟨n, hn, hn'⟩ := hN ((sliceExtensionTotalComparison _).obj ⟨V, y⟩)
    have hc := comparison_base_vertical φ eᵩ vᵩ V ((t.app ⟨op V⟩).toFunctor.obj y)
    have hb : (Over.forget S).IsHomLift (𝟙 V) n.base := hn ▸ over_vertical_id y.2
    have h := over_vertical_comp _ _ hc (over_vertical_comp _ _
      (comparison_base_vertical q e v V y) (over_vertical_comp _ _ hb (over_vertical_comp _ _
        (comparison_inv_base_vertical α eᵢ vᵢ V y)
        (comparison_inv_base_vertical q' e' v' V ((i.app ⟨op V⟩).toFunctor.obj y)))))
    refine ⟨(pointTotal (t ≫ f) V y).base, ?_⟩
    rw [hθ V y, ← hn', ← I.map_comp, ← I.map_comp, ← I.map_comp, ← I.map_comp]
    exact HasVerticalLabel.map _ h (𝟙 _) (over_vertical_id (pointTotal_base_left (t ≫ f) V y)))
  refine ⟨κ, fun V y y' ψ => ?_⟩
  have hI : ∀ {a b : (((P).singleObjSection.toFunctor.toPseudofunctor.comp B')).CoGrothendieck}
      (k : a ⟶ b) (l : b ⟶ a), k ≫ l = 𝟙 _ → I.map k ≫ I.map l = 𝟙 _ := fun k l h =>
    (I.map_comp k l).symm.trans ((congrArg I.map h).trans (I.map_id _))
  have hα : labelledArrowMap q' (conjugateArrow α eᵢ ψ) =
      I.map (Jq'.map (eᵢ.hom.app ⟨V, y⟩)) ≫ labelledArrowMap q' (labelledArrowMap α ψ) ≫
        I.map (Jq'.map (eᵢ.inv.app ⟨V, y'⟩)) :=
    (labelledArrowMap_comp q' _ _).trans (congrArg₂ (fun k l => k ≫ l)
      (labelledArrowMap_map q' _) ((labelledArrowMap_comp q' _ _).trans
        (congrArg (fun k => _ ≫ k) (labelledArrowMap_map q' _))))
  have hq : labelledArrowMap φ (conjugateArrow q e ψ) =
      I.map (Jφ.map (e.hom.app ⟨V, y⟩)) ≫ labelledArrowMap φ (labelledArrowMap q ψ) ≫
        I.map (Jφ.map (e.inv.app ⟨V, y'⟩)) :=
    (labelledArrowMap_comp φ _ _).trans (congrArg₂ (fun k l => k ≫ l)
      (labelledArrowMap_map φ _) ((labelledArrowMap_comp φ _ _).trans
        (congrArg (fun k => _ ≫ k) (labelledArrowMap_map φ _))))
  have hy := (hκ V y).trans (hθ V y)
  have hy' := (hκ V y').trans (hθ V y')
  refine (congrArg₂ (fun k l => k ≫ _ ≫ l ≫ _) hy hα).trans (Eq.trans ?_
    (congrArg₂ (fun k l => (_ ≫ k ≫ _) ≫ l) hq hy').symm)
  exact natural_aux (hI _ _ (e'.inv_hom_id_app _))
    (hI _ _ ((Jq'.map_comp _ _).symm.trans ((congrArg Jq'.map (eᵢ.inv_hom_id_app _)).trans
      (Jq'.map_id _)))) (hNn ψ).symm (hI _ _ (eᵩ.inv_hom_id_app _))
    (hI _ _ ((Jφ.map_comp _ _).symm.trans ((congrArg Jφ.map (e.inv_hom_id_app _)).trans
      (Jφ.map_id _))))

end HodgeAtoms.Stack
