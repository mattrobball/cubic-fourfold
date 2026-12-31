module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.equivariance_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cell_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# Prescribed components of a cell in the labelled total category

The components prescribed for the equivariance cell at a point hold exactly if the cell satisfies
the identity of `equivarianceComposite` in the labelled total category. The statement is for any
maps of slice extensions of the shape that occurs for a coherent group action.
-/

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r
set_option backward.isDefEq.respectTransparency false

/-- An endomorphism of a section with identity base is determined by its label. -/
private theorem exists_label_iff {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ GrpCat.{r}} (U : Cᵒᵖ)
    (t : P.obj U) {T : Type*} (b₀ : T)
    (Q : (P.singleObjSection.toFunctor.obj U ⟶ P.singleObjSection.toFunctor.obj U) → T → Prop) :
    (∃ (g : P.singleObjSection.toFunctor.obj U ⟶ P.singleObjSection.toFunctor.obj U)
      (_ : HEq g.fiber t) (_ : g.base = 𝟙 _) (b : T) (_ : HEq b b₀), Q g b) ↔
      Q (singleObjSectionLabel U t) b₀ := by
  constructor
  · rintro ⟨⟨g₀, g₁⟩, hg, hb, b, hb', h⟩
    obtain rfl := eq_of_heq hb'
    obtain rfl : g₀ = 𝟙 U := hb
    obtain rfl := eq_of_heq hg
    exact h
  · intro h
    exact ⟨singleObjSectionLabel U t, HEq.rfl, rfl, b₀, HEq.rfl, h⟩

/-- The component of the cell given by an equality of maps. -/
private theorem cellTotal_eqToIso {C : Type u₁} [Category.{v₁} C] {S : C}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {E : Type*} [Category* E]
    (I : Z.CoGrothendieck ⥤ E)
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : W ⟶ sliceExtension Z}
    (h : a = b) (V : C) (x : W.obj ⟨op V⟩) :
    ∃ hW : (sliceExtensionTotalComparison Z).obj ⟨V, (a.app ⟨op V⟩).toFunctor.obj x⟩ =
        (sliceExtensionTotalComparison Z).obj ⟨V, (b.app ⟨op V⟩).toFunctor.obj x⟩,
      cellTotal I (eqToIso h) V x = I.map (eqToHom hW) := by
  subst h
  exact ⟨rfl, rfl⟩

/-- The prescribed components of an arrow `κ`: up to equality of objects, `κ` is the image in the
total category of `u`, followed by the naturality component of `α` at `g` and `b`, followed by `v`,
where `u` and `v` correspond to the arrows `e₁` and `e₂`. -/
abbrev PrescribedComponents {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
    {B A : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
      Cat.{w, w'}} (α : B ⟶ A) {U : C} (g : P.obj (op U))
    (b : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
    {W₀ : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    {W₁ W₂ W₃ : (P.singleObjSection.toFunctor.toPseudofunctor.comp A).CoGrothendieck}
    (e₁ : W₁ ⟶ (CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj W₀)
    (e₂ : (CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj ⟨U, b⟩ ⟶ W₂)
    (κ : W₁ ⟶ W₃) : Prop :=
  ∃ (g' : P.singleObjSection.toFunctor.obj (op U) ⟶ P.singleObjSection.toFunctor.obj (op U))
        (_ : HEq g'.fiber g) (_ : g'.base = 𝟙 _)
        (b' : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩) (_ : HEq b' b)
        (c d : A.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩) (_ : HEq c W₁.fiber)
        (_ : HEq d W₂.fiber)
        (u : c ⟶ (α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj
          ((B.map g'.toLoc).toFunctor.obj b'))
        (v : (α.app ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj b' ⟶ d),
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp A) U).map u) e₁ ∧
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp A) U).map v) e₂ ∧
      HEq κ ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp A) U).map
        (u ≫ (α.naturality g'.toLoc).hom.toNatTrans.app b' ≫
          (A.map g'.toLoc).toFunctor.map v))

/-- The prescribed components hold exactly if the arrows satisfy an identity in the labelled total
category. -/
private theorem prescribedComponents_iff {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
    {B A : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
      Cat.{w, w'}} (α : B ⟶ A) {U : C} (g : P.obj (op U))
    (b : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
    {W₀ : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    (t₀ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj W₀ ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj ⟨U, b⟩)
    (ht₀ : ∃ h₀ : W₀ = ⟨U, (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj b⟩,
      t₀ = (labelledTotalInclusion B P.singleObjSection.toFunctor).map (eqToHom h₀) ≫
        labelArrow B g b)
    {W₁ W₂ W₂' W₃ : (P.singleObjSection.toFunctor.toPseudofunctor.comp A).CoGrothendieck}
    (e₁ : W₁ ⟶ (CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj W₀)
    (h₁ : (CoGrothendieck.forget _).IsHomLift (𝟙 W₀.base) e₁)
    (e₂ : (CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj ⟨U, b⟩ ⟶ W₂)
    (h₂ : (CoGrothendieck.forget _).IsHomLift (𝟙 U) e₂)
    (m : (labelledTotalInclusion A P.singleObjSection.toFunctor).obj W₂ ⟶
      (labelledTotalInclusion A P.singleObjSection.toFunctor).obj W₂')
    (hm : ∃ hW : W₂ = W₂', m = (labelledTotalInclusion A P.singleObjSection.toFunctor).map
      (eqToHom hW))
    (gX : P.obj (op W₂'.base)) (hg : W₂'.base = U → HEq gX g)
    (t₃ : (labelledTotalInclusion A P.singleObjSection.toFunctor).obj W₃ ⟶
      (labelledTotalInclusion A P.singleObjSection.toFunctor).obj W₂')
    (ht₃ : ∃ h₃ : W₃ = ⟨W₂'.base, (A.map (singleObjSectionLabel (op W₂'.base) gX).toLoc).toFunctor.obj
        W₂'.fiber⟩,
      t₃ = (labelledTotalInclusion A P.singleObjSection.toFunctor).map (eqToHom h₃) ≫
        labelArrow A gX W₂'.fiber) (κ κ' : W₁ ⟶ W₃) (hκ : κ = κ') :
    PrescribedComponents α g b e₁ e₂ κ ↔
    (labelledTotalInclusion A P.singleObjSection.toFunctor).map κ' ≫ t₃ =
      (labelledTotalInclusion A P.singleObjSection.toFunctor).map e₁ ≫ labelledArrowMap α t₀ ≫
        (labelledTotalInclusion A P.singleObjSection.toFunctor).map e₂ ≫ m := by
  subst hκ
  obtain ⟨h₀, rfl⟩ := ht₀
  obtain ⟨hW, rfl⟩ := hm
  subst hW
  obtain ⟨h₃, rfl⟩ := ht₃
  have hb : W₂.base = U := IsHomLift.codomain_eq (CoGrothendieck.forget _) (𝟙 U) e₂
  refine (exists_label_iff (op U) g b _).trans
    ((cellComponent_iff α g b h₀ e₁ h₁ e₂ h₂ gX (hg hb) h₃ κ).trans (iff_of_eq ?_))
  refine congrArg (fun k => _ = k) (congrArg (fun k => _ ≫ _ ≫ k) ?_)
  exact ((congrArg (fun k => _ ≫ k) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)).symm

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B A : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}} (α : B ⟶ A)
  {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp A)}
  (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}

/-- The components prescribed at a point `z` over `V` for a cell from `actY ≫ i`, where `pt` is the
label of the arrow from the image of `z` under `actY` to its image under `prY`. -/
abbrev CellComponentsAt
    (actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B))
    {t : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp A)}
    (cell : actY ≫ i ≅ t) (V : C) (z : W.obj ⟨op V⟩)
    (pt : P.obj (op (pointTotal prY V z).base)) : Prop :=
  PrescribedComponents α pt (pointTotal prY V z).fiber (W₀ := pointTotal actY V z)
    (W₁ := pointTotal (actY ≫ i) V z) (W₂ := pointTotal (prY ≫ i) V z) (W₃ := pointTotal t V z)
    (e.hom.app ⟨V, (actY.app ⟨op V⟩).toFunctor.obj z⟩)
    (e.inv.app ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩)
    ((sliceExtensionTotalComparison (P.singleObjSection.toFunctor.toPseudofunctor.comp A)).map
      ((CoGrothendieck.ι (sliceExtension
        (P.singleObjSection.toFunctor.toPseudofunctor.comp A)) V).map
          ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z)))

variable (vertical : ∀ z, (CoGrothendieck.forget _).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp A)}
  {j : W ⟶ W'} (hpr : prY ≫ i = j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) prY)
  (tX : totalAfter (labelledTotalInclusion A P.singleObjSection.toFunctor) actX ≅
    totalAfter (labelledTotalInclusion A P.singleObjSection.toFunctor) prX)

include vertical in
/-- The inverse of a vertical comparison is vertical. -/
private theorem comparison_inv_vertical
    (y : (sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).CoGrothendieck) :
    (CoGrothendieck.forget (P.singleObjSection.toFunctor.toPseudofunctor.comp A)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison
        (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj y).base) (e.inv.app y) :=
  @IsHomLift.lift_id_inv _ _ _ _
    (CoGrothendieck.forget (P.singleObjSection.toFunctor.toPseudofunctor.comp A))
    ((sliceExtensionTotalComparison
      (P.singleObjSection.toFunctor.toPseudofunctor.comp B)).obj y).base _ _ (e.app y) (vertical y)

include vertical in
/-- At a point, the prescribed components hold exactly if the cell satisfies the identity in the
labelled total category. -/
theorem cellComponentsAt_iff (cell : actY ≫ i ≅ j ≫ actX) (V : C) (z : W.obj ⟨op V⟩)
    (ptY : P.obj (op (pointTotal prY V z).base))
    (hY : ∃ h : pointTotal actY V z = ⟨(pointTotal prY V z).base,
        (B.map (singleObjSectionLabel (op (pointTotal prY V z).base) ptY).toLoc).toFunctor.obj
          (pointTotal prY V z).fiber⟩,
      tY.hom.app ⟨V, z⟩ =
        (labelledTotalInclusion B P.singleObjSection.toFunctor).map (eqToHom h) ≫
          labelArrow B ptY (pointTotal prY V z).fiber)
    (ptX : P.obj (op (pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).base))
    (hX : ∃ h : pointTotal actX V ((j.app ⟨op V⟩).toFunctor.obj z) =
        ⟨(pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).base,
          (A.map (singleObjSectionLabel
            (op (pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).base) ptX).toLoc).toFunctor.obj
              (pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).fiber⟩,
      tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
        (labelledTotalInclusion A P.singleObjSection.toFunctor).map (eqToHom h) ≫
          labelArrow A ptX (pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).fiber)
    (hpt : (pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z)).base = (pointTotal prY V z).base →
      HEq ptX ptY) :
    CellComponentsAt α e actY prY cell V z ptY ↔
      EquivarianceCellIdentityAt α e (eqToIso hpr) tY tX cell V z :=
  prescribedComponents_iff α ptY (pointTotal prY V z).fiber (W₀ := pointTotal actY V z)
    (tY.hom.app ⟨V, z⟩) hY
    (W₁ := pointTotal (actY ≫ i) V z) (W₂ := pointTotal (prY ≫ i) V z)
    (W₂' := pointTotal prX V ((j.app ⟨op V⟩).toFunctor.obj z))
    (W₃ := pointTotal actX V ((j.app ⟨op V⟩).toFunctor.obj z))
    (e.hom.app ⟨V, (actY.app ⟨op V⟩).toFunctor.obj z⟩)
    (vertical ⟨V, (actY.app ⟨op V⟩).toFunctor.obj z⟩)
    (e.inv.app ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩)
    (comparison_inv_vertical α e vertical ⟨V, (prY.app ⟨op V⟩).toFunctor.obj z⟩)
    (cellTotal (labelledTotalInclusion A P.singleObjSection.toFunctor) (eqToIso hpr) V z)
    (cellTotal_eqToIso (labelledTotalInclusion A P.singleObjSection.toFunctor) hpr V z)
    ptX hpt (tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩) hX
    ((sliceExtensionTotalComparison (P.singleObjSection.toFunctor.toPseudofunctor.comp A)).map
      ((CoGrothendieck.ι (sliceExtension
        (P.singleObjSection.toFunctor.toPseudofunctor.comp A)) V).map
          ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z)))
    ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z).1
    (sliceExtensionTotalComparison_map_vertical
      (P.singleObjSection.toFunctor.toPseudofunctor.comp A)
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z))

end HodgeAtoms.Stack
