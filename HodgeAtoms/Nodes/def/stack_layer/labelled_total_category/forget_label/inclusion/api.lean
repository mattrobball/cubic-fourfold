module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

/-!
# Arrows of a total category from arrows without labels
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
variable {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- An arrow after forgetting trivial labels comes from an arrow of the total category, over the same
arrow of the base as every labelled arrow with the same image. -/
theorem exists_forget_inclusion_map_eq
    {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp Drop(P, K)).CoGrothendieck}
    (φ : Fgt(P, K).obj (Inc(P, Drop(P, K)).obj x) ⟶ Fgt(P, K).obj (Inc(P, Drop(P, K)).obj y)) :
    ∃ f : x ⟶ y, Fgt(P, K).map (Inc(P, Drop(P, K)).map f) = φ ∧
      ∀ ψ : Inc(P, Drop(P, K)).obj x ⟶ Inc(P, Drop(P, K)).obj y, Fgt(P, K).map ψ = φ →
        f.base = labelledArrowBase ψ :=
  ⟨⟨φ.base.unop.unop, φ.fiber⟩, rfl, fun ψ h => by subst h; rfl⟩

/-- The inclusion of the total category in the labelled total category, followed by forgetting the
labels, is faithful. -/
theorem labelledTotalForget_inclusion_faithful :
    (Inc(P, Drop(P, K)) ⋙ Fgt(P, K)).Faithful where
  map_injective {x y} f g h := by
    obtain ⟨hb, hf⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (Quiver.Hom.op_inj (Quiver.Hom.op_inj hb)) hf

end HodgeAtoms.Stack
