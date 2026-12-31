module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.AlgebraicGeometry.Pullbacks

public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace HodgeAtoms

universe u

/-- Restricting scalars along a monoid homomorphism preserves the fixed-point
equation: if `i` is fixed for the `G'`-action, it is fixed for the restricted
`G`-action. -/
@[blueprint "fixed_transport"]
theorem fixed_of_scalarRestriction {S : Scheme.{u}} {G G' Y W : Over S}
    [MonObj G] [MonObj G'] (φ : G ⟶ G') [IsMonHom φ] (act : ModObj G' W)
    (i : Y ⟶ W) (h : (G' ◁ i) ≫ act.smul = snd G' Y ≫ i) :
    (G ◁ i) ≫ (Mod.scalarRestriction φ W).smul = snd G Y ≫ i := by
  rw [Mod.scalarRestriction_smul, ← Category.assoc]
  change ((G ⊴ₗ i) ≫ (φ ⊵ₗ W)) ≫ act.smul = snd G Y ≫ i
  have h' : (G' ⊴ₗ i) ≫ act.smul = snd G' Y ≫ i := h
  rw [MonoidalCategory.MonoidalLeftAction.action_exchange, Category.assoc, h',
    ← Category.assoc, MonoidalCategory.selfLeftAction_actionHomLeft,
    CartesianMonoidalCategory.whiskerRight_snd]

/-- Transporting an action along an isomorphism of monoid objects preserves
the fixed-point equation. -/
theorem fixed_of_ofIso {S : Scheme.{u}} {G G' Y W : Over S}
    [MonObj G] [MonObj G'] (e : G ≅ G') [IsMonHom e.hom] (act : ModObj G W)
    (i : Y ⟶ W) (h : (G ◁ i) ≫ act.smul = snd G Y ≫ i) :
    (G' ◁ i) ≫ (ModObj.ofIso e (Iso.refl W)).smul = snd G' Y ≫ i := by
  rw [ModObj.ofIso_smul]
  simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id]
  change (G' ◁ i) ≫ (e.inv ▷ W) ≫ act.smul = snd G' Y ≫ i
  rw [← Category.assoc]
  have hex : (G' ◁ i) ≫ (e.inv ▷ W) = (e.inv ▷ Y) ≫ (G ◁ i) := by
    change ((𝟙 G') ⊗ₘ i) ≫ (e.inv ⊗ₘ (𝟙 W)) = (e.inv ⊗ₘ (𝟙 Y)) ≫ ((𝟙 G) ⊗ₘ i)
    rw [MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  rw [hex, Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]

end HodgeAtoms
