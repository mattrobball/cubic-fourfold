module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells

/-!
# Cancellation of arrows of a total category
-/

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

/-- In the total category of a diagram of groupoids, an arrow is determined by its base and its
composite with a further arrow. -/
theorem coGrothendieck_cancel {C : Type u₁} [Category.{v₁} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}} (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x y z : F.CoGrothendieck} (p q : x ⟶ y) (k : y ⟶ z) (hb : p.base = q.base)
    (h : p ≫ k = q ≫ k) : p = q := by
  obtain ⟨b, p⟩ := p
  obtain ⟨c, q⟩ := q
  obtain rfl : b = c := hb
  have h' := Pseudofunctor.CoGrothendieck.Hom.congr h
  rw [eqToHom_refl] at h'
  have h₁ : p ≫ (F.map b.op.toLoc).toFunctor.map k.fiber ≫
        (F.mapComp k.base.op.toLoc b.op.toLoc).inv.toNatTrans.app z.fiber =
      q ≫ (F.map b.op.toLoc).toFunctor.map k.fiber ≫
        (F.mapComp k.base.op.toLoc b.op.toLoc).inv.toNatTrans.app z.fiber :=
    h'.trans (Category.comp_id _)
  have : IsGroupoid (F.obj ⟨op x.base⟩) := hF _
  obtain rfl : p = q := (cancel_mono _).mp h₁
  rfl

open Stack in
/-- Two arrows with the same label over the identity are equal if they are equal after an arrow of the
restricted total category. -/
theorem hasVerticalLabel_cancel {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
    {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{w, w'}}
    (hF : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((P.singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    {x y z : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck} {V : C}
    {b : Over S} {g : P.obj (op b)}
    {φ ψ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y} [IsIso φ]
    (hφ : HasVerticalLabel V g φ) (hψ : HasVerticalLabel V g ψ) (k : y ⟶ z)
    (h : φ ≫ (labelledTotalInclusion B P.singleObjSection.toFunctor).map k =
      ψ ≫ (labelledTotalInclusion B P.singleObjSection.toFunctor).map k) : φ = ψ := by
  have h₁ := (HasVerticalLabel.inv (IsIso.hom_inv_id φ) (IsIso.inv_hom_id φ) hφ).comp hψ
  rw [inv_mul_cancel] at h₁
  obtain ⟨f, hf, hf'⟩ := h₁.exists_map_eq
  have hy : y.base.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) f.base
  have h₂ : f ≫ k = 𝟙 y ≫ k := by
    refine (labelledTotalInclusion B P.singleObjSection.toFunctor).map_injective ?_
    rw [CategoryTheory.Functor.map_comp, hf', Category.assoc, ← h, IsIso.inv_hom_id_assoc,
      Category.id_comp]
  have h₃ : f = 𝟙 y := coGrothendieck_cancel hF f (𝟙 y) k
    (over_vertical_unique _ _ hf (over_vertical_id hy)) h₂
  rw [h₃, CategoryTheory.Functor.map_id] at hf'
  rw [← Category.comp_id φ, hf', IsIso.hom_inv_id_assoc]

end HodgeAtoms
