module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_cell
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.label_free_image
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_compat
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# The label cells of an equivariant map of quotients, in the fibres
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

/-- Equal arrows can be exchanged in a composite of three. -/
private theorem comp_three_congr {T : Type*} [Category* T] {a b c d : T} {x₁ u₁ : a ⟶ b}
    {x₂ u₂ : b ⟶ c} {x₃ u₃ : c ⟶ d} (h₁ : x₁ = u₁) (h₂ : x₂ = u₂) (h₃ : x₃ = u₃) :
    x₁ ≫ x₂ ≫ x₃ = u₁ ≫ u₂ ≫ u₃ := by
  subst h₁ h₂ h₃
  rfl

/-- The image without labels of a composite of three arrows of a fibre. -/
private theorem tot_comp {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} (V : C)
    {a b c d : (Ext(P, Drop(P, K))).obj ⟨op V⟩} (x₁ : a ⟶ b) (x₂ : b ⟶ c) (x₃ : c ⟶ d) :
    Tot(P, K, V; x₁ ≫ x₂ ≫ x₃) = Tot(P, K, V; x₁) ≫ Tot(P, K, V; x₂) ≫ Tot(P, K, V; x₃) := by
  simp only [Functor.map_comp]

/-- An arrow of a fibre is determined by its image without labels. -/
private theorem tot_injective {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} (V : C)
    {a b : (Ext(P, Drop(P, K))).obj ⟨op V⟩} {x y : a ⟶ b}
    (h : Tot(P, K, V; x) = Tot(P, K, V; y)) : x = y := by
  have : (Pseudofunctor.CoGrothendieck.ι Ext(P, Drop(P, K)) V).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful V
  have := sliceExtensionTotalComparison_isEquivalence ((P).singleObjSection.toFunctor.toPseudofunctor.comp
    Drop(P, K))
  have : (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).Faithful := labelledTotalForget_inclusion_faithful
  exact (Pseudofunctor.CoGrothendieck.ι Ext(P, Drop(P, K)) V).map_injective
    ((sliceExtensionTotalComparison _).map_injective
      ((Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).map_injective h))

/-- The component without labels, as the image of the arrow of the total category. -/
private theorem labelFreeCell_eq_total {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : W ⟶ Ext(P, Drop(P, K))}
    (m : a ≅ b) (V : C) (z : W.obj ⟨op V⟩) :
    labelFreeCell m V z = Fgt(P, K).map (Inc(P, Drop(P, K)).map
      ((sliceExtensionTotalComparison _).map At(m, V; z))) :=
  (labelFreeCell_eq m V z).trans (congrArg Fgt(P, K).map (cellTotal_eq_map_ι _ m V z))

/-- The image without labels of the component of a cell. -/
private theorem labelFreeImage_cellTotal {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : W ⟶ Ext(P, B)}
    (m : a ≅ b) (V : C) (z : W.obj ⟨op V⟩) :
    labelFreeImage q e (y := F(a, V; z)) (y' := F(b, V; z)) (cellTotal Inc(P, B) m V z) =
      Fgt(P, K).map (Inc(P, Drop(P, K)).map ((sliceExtensionTotalComparison _).map
        ((Pseudofunctor.CoGrothendieck.ι _ V).map
          (Mp(t, V; show F(a, V; z) ⟶ F(b, V; z) from Cp(m, V; z)))))) :=
  (congrArg (labelFreeImage q e) (cellTotal_eq_map_ι _ m V z)).trans
    ((labelFreeImage_map q e _).trans
      (congrArg (fun k => Fgt(P, K).map (Inc(P, Drop(P, K)).map ((sliceExtensionTotalComparison _).map k)))
        (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t V
          (show F(a, V; z) ⟶ F(b, V; z) from Cp(m, V; z)))))

/-- The component without labels of a cell between composites, as the image of the fibre arrow. -/
private theorem labelFreeCell_ofComp {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {W A A' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a : W ⟶ A} {a' : W ⟶ A'}
    {b : A ⟶ Ext(P, Drop(P, K))} {b' : A' ⟶ Ext(P, Drop(P, K))} (m : a ≫ b ≅ a' ≫ b')
    (V : C) (z : W.obj ⟨op V⟩) :
    (show Pt(P, K, V; F(b, V; F(a, V; z))) ⟶ Pt(P, K, V; F(b', V; F(a', V; z)))
        from labelFreeCell m V z) =
      Tot(P, K, V; (show F(b, V; F(a, V; z)) ⟶ F(b', V; F(a', V; z)) from Cp(m, V; z))) :=
  labelFreeCell_eq_total m V z

/-- The image without labels of the component of a cell between composites. -/
private theorem labelFreeImage_ofComp {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    {W A A' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a : W ⟶ A} {a' : W ⟶ A'}
    {b : A ⟶ Ext(P, B)} {b' : A' ⟶ Ext(P, B)} (m : a ≫ b ≅ a' ≫ b')
    (V : C) (z : W.obj ⟨op V⟩) :
    labelFreeImage q e (y := F(b, V; F(a, V; z))) (y' := F(b', V; F(a', V; z)))
        (cellTotal Inc(P, B) m V z) =
      Tot(P, K, V; (Mp(t, V; show F(b, V; F(a, V; z)) ⟶ F(b', V; F(a', V; z)) from Cp(m, V; z)))) :=
  labelFreeImage_cellTotal q e m V z

/-- The image without labels of the first path of an identity in a fibre. -/
private theorem tot_first
    {B B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {i : Ext(P, B) ⟶ Ext(P, B')} {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))}
    (q' : B' ⟶ Drop(P, K')) {t' : Ext(P, B') ⟶ Ext(P, Drop(P, K'))} (e' : Cmp(P, q'; t'))
    (φ : Drop(P, K) ⟶ Drop(P, K')) {f : Ext(P, Drop(P, K)) ⟶ Ext(P, Drop(P, K'))} (eᵩ : Cmp(P, φ; f))
    (κ : t ≫ f ≅ i ≫ t')
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    {act' : W' ⟶ Ext(P, B')} {j : W ⟶ W'}
    (c : act ≫ i ≅ j ≫ act') (V : C) (z : W.obj ⟨op V⟩)
    (l : pr ≫ t ≅ act ≫ t) :
    Tot(P, K', V;
      (Mp(f, V; show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(l, V; z)) ≫
      (show F(f, V; F(t, V; F(act, V; z))) ⟶ F(t', V; F(i, V; F(act, V; z))) from Cp(κ, V; F(act, V; z))) ≫
      Mp(t', V; show F(i, V; F(act, V; z)) ⟶ F(act', V; F(j, V; z)) from Cp(c, V; z)))) =
    labelFreeImage φ eᵩ (y := F(t, V; F(pr, V; z))) (y' := F(t, V; F(act, V; z)))
        (cellTotal Inc(P, Drop(P, K)) l V z) ≫
      (show Pt(P, K', V; F(f, V; F(t, V; F(act, V; z)))) ⟶ Pt(P, K', V; F(t', V; F(i, V; F(act, V; z))))
        from labelFreeCell κ V F(act, V; z)) ≫
      labelFreeImage q' e' (y := F(i, V; F(act, V; z))) (y' := F(act', V; F(j, V; z)))
        (cellTotal Inc(P, B') c V z) :=
  (tot_comp V _ _ _).trans (comp_three_congr (labelFreeImage_ofComp φ eᵩ l V z).symm
    (labelFreeCell_ofComp κ V F(act, V; z)).symm (labelFreeImage_ofComp q' e' c V z).symm)

/-- The image without labels of the second path of an identity in a fibre. -/
private theorem tot_second
    {B B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {i : Ext(P, B) ⟶ Ext(P, B')} {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))}
    (q' : B' ⟶ Drop(P, K')) {t' : Ext(P, B') ⟶ Ext(P, Drop(P, K'))} (e' : Cmp(P, q'; t'))
    {f : Ext(P, Drop(P, K)) ⟶ Ext(P, Drop(P, K'))}
    (κ : t ≫ f ≅ i ≫ t')
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {pr : W ⟶ Ext(P, B)}
    {act' pr' : W' ⟶ Ext(P, B')} {j : W ⟶ W'} (H : pr ≫ i ≅ j ≫ pr')
    (V : C) (z : W.obj ⟨op V⟩)
    (m : pr' ≫ t' ≅ act' ≫ t') :
    Tot(P, K', V;
      ((show F(f, V; F(t, V; F(pr, V; z))) ⟶ F(t', V; F(i, V; F(pr, V; z))) from Cp(κ, V; F(pr, V; z))) ≫
      Mp(t', V; show F(i, V; F(pr, V; z)) ⟶ F(pr', V; F(j, V; z)) from Cp(H, V; z)) ≫
      (show F(t', V; F(pr', V; F(j, V; z))) ⟶ F(t', V; F(act', V; F(j, V; z))) from Cp(m, V; F(j, V; z))))) =
    (show Pt(P, K', V; F(f, V; F(t, V; F(pr, V; z)))) ⟶ Pt(P, K', V; F(t', V; F(i, V; F(pr, V; z))))
        from labelFreeCell κ V F(pr, V; z)) ≫
      labelFreeImage q' e' (y := F(i, V; F(pr, V; z))) (y' := F(pr', V; F(j, V; z)))
        (cellTotal Inc(P, B') H V z) ≫
      (show Pt(P, K', V; F(t', V; F(pr', V; F(j, V; z)))) ⟶ Pt(P, K', V; F(t', V; F(act', V; F(j, V; z))))
        from labelFreeCell m V F(j, V; z)) :=
  (tot_comp V _ _ _).trans (comp_three_congr (labelFreeCell_ofComp κ V F(pr, V; z)).symm
    (labelFreeImage_ofComp q' e' H V z).symm (labelFreeCell_ofComp m V F(j, V; z)).symm)

/-- An identity of the components of cells without labels holds in the fibre. -/
private theorem fibre_of_labelFree
    {B B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {i : Ext(P, B) ⟶ Ext(P, B')} {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))}
    (q' : B' ⟶ Drop(P, K')) {t' : Ext(P, B') ⟶ Ext(P, Drop(P, K'))} (e' : Cmp(P, q'; t'))
    (φ : Drop(P, K) ⟶ Drop(P, K')) {f : Ext(P, Drop(P, K)) ⟶ Ext(P, Drop(P, K'))} (eᵩ : Cmp(P, φ; f))
    (κ : t ≫ f ≅ i ≫ t')
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    {act' pr' : W' ⟶ Ext(P, B')} {j : W ⟶ W'} (H : pr ≫ i ≅ j ≫ pr')
    (c : act ≫ i ≅ j ≫ act') (V : C) (z : W.obj ⟨op V⟩)
    (l : pr ≫ t ≅ act ≫ t) (m : pr' ≫ t' ≅ act' ≫ t')
    (key :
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
        from labelFreeCell m V F(j, V; z))) :
    Mp(f, V; show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(l, V; z)) ≫
      (show F(f, V; F(t, V; F(act, V; z))) ⟶ F(t', V; F(i, V; F(act, V; z))) from Cp(κ, V; F(act, V; z))) ≫
      Mp(t', V; show F(i, V; F(act, V; z)) ⟶ F(act', V; F(j, V; z)) from Cp(c, V; z)) =
    (show F(f, V; F(t, V; F(pr, V; z))) ⟶ F(t', V; F(i, V; F(pr, V; z))) from Cp(κ, V; F(pr, V; z))) ≫
      Mp(t', V; show F(i, V; F(pr, V; z)) ⟶ F(pr', V; F(j, V; z)) from Cp(H, V; z)) ≫
      (show F(t', V; F(pr', V; F(j, V; z))) ⟶ F(t', V; F(act', V; F(j, V; z))) from Cp(m, V; F(j, V; z))) :=
  tot_injective V ((tot_first q' e' φ eᵩ κ c V z l).trans (key.trans (tot_second q' e' κ H V z m).symm))

/-- Let `α` be an equivariant map over `i`, let `t` and `t'` be quotient maps of its source and target,
and let `f` be a map of the quotients which forgets labels. If a cell `κ` from `t ≫ f` to `i ≫ t'` is
natural for labelled arrows, then in the fibres of the quotient of the target it carries the label cell
of `t` and the equivariance cell of `α` to the label cell of `t'`. -/
theorem IsQuotientLabelCell.fibre_compat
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
    Mp(f, V; show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(l, V; z)) ≫
      (show F(f, V; F(t, V; F(act, V; z))) ⟶ F(t', V; F(i, V; F(act, V; z))) from Cp(κ, V; F(act, V; z))) ≫
      Mp(t', V; show F(i, V; F(act, V; z)) ⟶ F(act', V; F(j, V; z)) from Cp(c, V; z)) =
    (show F(f, V; F(t, V; F(pr, V; z))) ⟶ F(t', V; F(i, V; F(pr, V; z))) from Cp(κ, V; F(pr, V; z))) ≫
      Mp(t', V; show F(i, V; F(pr, V; z)) ⟶ F(pr', V; F(j, V; z)) from Cp(H, V; z)) ≫
      (show F(t', V; F(pr', V; F(j, V; z))) ⟶ F(t', V; F(act', V; F(j, V; z))) from Cp(m, V; F(j, V; z))) := by
  have key := hl.equivariance_compat α eᵢ q e q' e' φ eᵩ drop κ natural H tr tr' c V z hc l m hm
  exact fibre_of_labelFree q' e' φ eᵩ κ H c V z l m key

end HodgeAtoms.Stack
