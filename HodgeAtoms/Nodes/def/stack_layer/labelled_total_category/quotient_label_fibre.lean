module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_total
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.quotient_label_natural

/-!
# The cell of an equivariant map of quotients, in the fibres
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

/-- Let `α` be an equivariant map over `i`, let `q` and `q'` be transformations to stacks without labels
giving maps `t` and `t'`, and let `φ` be a map of these stacks giving `f`, with `q ≫ φ ≅ α ≫ q'`. There is a
cell `κ` from `t ≫ f` to `i ≫ t'` which, in the fibres, carries every label cell of `t` and the equivariance
cell of `α` to every label cell of `t'`. -/
theorem exists_cell_fibre_compat
    {B B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : B ⟶ B') {i : Ext(P, B) ⟶ Ext(P, B')} (eᵢ : Cmp(P, α; i))
    (vᵢ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (eᵢ.hom.app z))
    (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
    (v : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (q' : B' ⟶ Drop(P, K')) {t' : Ext(P, B') ⟶ Ext(P, Drop(P, K'))} (e' : Cmp(P, q'; t'))
    (v' : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e'.hom.app z))
    (φ : Drop(P, K) ⟶ Drop(P, K')) {f : Ext(P, Drop(P, K)) ⟶ Ext(P, Drop(P, K'))} (eᵩ : Cmp(P, φ; f))
    (vᵩ : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (eᵩ.hom.app z))
    (θ : q ≫ φ ≅ α ≫ q')
    (drop : ∀ (V : C) (y : (Ext(P, Drop(P, K))).obj ⟨op V⟩)
      (ψ : Inc(P, Drop(P, K)).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩) ⟶
        Inc(P, Drop(P, K)).obj ((sliceExtensionTotalComparison _).obj ⟨V, y⟩)),
      Fgt(P, K).map ψ = 𝟙 _ → Fgt(P, K').map (labelledArrowMap φ ψ) = 𝟙 _)
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
    {act' pr' : W' ⟶ Ext(P, B')} {j : W ⟶ W'} (H : pr ≫ i ≅ j ≫ pr')
    (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)
    (tr' : totalAfter Inc(P, B') act' ≅ totalAfter Inc(P, B') pr')
    (c : act ≫ i ≅ j ≫ act')
    (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), EquivarianceCellIdentityAt α eᵢ H tr tr' c V z) :
    ∃ κ : t ≫ f ≅ i ≫ t', ∀ (m : pr' ≫ t' ≅ act' ≫ t') (_ : IsQuotientLabelCell q' e' tr' m)
      (l : pr ≫ t ≅ act ≫ t) (_ : IsQuotientLabelCell q e tr l) (V : C) (z : W.obj ⟨op V⟩),
      Mp(f, V; show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp(l, V; z)) ≫
        (show F(f, V; F(t, V; F(act, V; z))) ⟶ F(t', V; F(i, V; F(act, V; z))) from Cp(κ, V; F(act, V; z))) ≫
        Mp(t', V; show F(i, V; F(act, V; z)) ⟶ F(act', V; F(j, V; z)) from Cp(c, V; z)) =
      (show F(f, V; F(t, V; F(pr, V; z))) ⟶ F(t', V; F(i, V; F(pr, V; z))) from Cp(κ, V; F(pr, V; z))) ≫
        Mp(t', V; show F(i, V; F(pr, V; z)) ⟶ F(pr', V; F(j, V; z)) from Cp(H, V; z)) ≫
        (show F(t', V; F(pr', V; F(j, V; z))) ⟶ F(t', V; F(act', V; F(j, V; z))) from Cp(m, V; F(j, V; z))) :=
  (exists_cell_natural_of_comp_iso α eᵢ vᵢ q e v q' e' v' φ eᵩ vᵩ θ).imp fun κ natural m hm l hl V z =>
    hl.fibre_compat α eᵢ q e q' e' φ eᵩ drop κ natural H tr tr' c V z (hc V z) l m hm

end HodgeAtoms.Stack
