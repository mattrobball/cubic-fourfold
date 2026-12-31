module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total

public section
open CategoryTheory Opposite HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe w w' v u
set_option backward.isDefEq.respectTransparency false

/-- A family of vertical comparisons which intertwines two translations after
a faithful inclusion assembles to an invertible modification. -/
theorem isoOfTranslatedComponents
    {C : Type u} [Category.{v} C] {S : C}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, max u v w'}}
    {E : Type*} [Category* E] (I : Z.CoGrothendieck ⥤ E) [I.Faithful]
    (α β : X ⟶ sliceExtension Z)
    {Q : X.CoGrothendieck ⥤ E}
    (a : (CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z) ⋙ I ≅ Q)
    (b : (CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z) ⋙ I ⟶ Q)
    (R : ∀ x : X.CoGrothendieck, ((CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z).obj x ⟶
        (CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z).obj x) → Prop)
    (h : ∀ x, ∃ f, R x f ∧ IsIso f ∧ (totalProj Z).IsHomLift (𝟙 x.base) f ∧
      I.map f ≫ b.app x = a.hom.app x) :
    ∃ θ : α ≅ β, ∀ (V : C) (z : X.obj ⟨op V⟩),
      R ⟨V, z⟩ ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1 := by
  choose f hf hi hl he using h
  let μ : CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z ≅
      CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z :=
    NatIso.ofComponents (fun x => asIso (f x)) (by
      intro x y k
      have := IsIso.of_isIso_fac_left (he y)
      apply I.map_injective
      change I.map (_ ≫ f y) = I.map (f x ≫ _)
      rw [I.map_comp, I.map_comp]
      apply (cancel_mono (b.app y)).mp
      rw [Category.assoc, he, Category.assoc]
      exact (a.hom.naturality k).trans (by
        rw [← he, Category.assoc, ← b.naturality]
        rfl))
  obtain ⟨θ, hθ⟩ := exists_strongTransIso_of_totalComparison α β μ hl
  exact ⟨θ, fun V z => (hθ V z).symm ▸ (show R ⟨V, z⟩ (μ.hom.app ⟨V, z⟩) from hf _)⟩
end HodgeAtoms
