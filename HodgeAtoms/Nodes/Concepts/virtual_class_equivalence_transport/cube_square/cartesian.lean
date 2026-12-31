module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public section

open CategoryTheory
open Stacks.CategoryTheory.Limits.CategoricalPullback
open CategoryTheory.Limits.CategoricalPullback (swap swap_obj swap_map_heq)

namespace HodgeAtoms.Stack

/-- Exchanging the two sides of a 2-Cartesian square of categories gives a 2-Cartesian square. -/
theorem squareComparison_symm_isEquivalence {W X Z S : Type*} [Category* W] [Category* X]
    [Category* Z] [Category* S] (a : W ⥤ X) (u : W ⥤ Z) (r : X ⥤ S) (b : Z ⥤ S)
    (α : a ⋙ r ≅ u ⋙ b) (h : (squareComparison a u r b α).IsEquivalence) :
    (squareComparison u a b r α.symm).IsEquivalence := by
  have he : squareComparison a u r b α ⋙ swap r b = squareComparison u a b r α.symm :=
    Functor.hext (fun x => swap_obj r b ((squareComparison a u r b α).obj x))
      (fun _ _ f => swap_map_heq r b ((squareComparison a u r b α).map f))
  rw [← he]
  infer_instance

/-- In a commuting cube of categories whose front, back and right faces are 2-Cartesian, the left
face is 2-Cartesian. The front and back faces are the squares of `U₁` and `U₂`, and the right
face compares `C₂ ⥤ B₂` with `C₁ ⥤ B₁`. -/
theorem cube_leftFace_isEquivalence {U₁ U₂ M₁ M₂ C₁ C₂ B₁ B₂ : Type*}
    [Category* U₁] [Category* U₂] [Category* M₁] [Category* M₂]
    [Category* C₁] [Category* C₂] [Category* B₁] [Category* B₂]
    {π₁ : U₁ ⥤ M₁} {ρ₁ : U₁ ⥤ C₁} {p₁ : M₁ ⥤ B₁} {q₁ : C₁ ⥤ B₁} (e₁ : π₁ ⋙ p₁ ≅ ρ₁ ⋙ q₁)
    {π₂ : U₂ ⥤ M₂} {ρ₂ : U₂ ⥤ C₂} {p₂ : M₂ ⥤ B₂} {q₂ : C₂ ⥤ B₂} (e₂ : π₂ ⋙ p₂ ≅ ρ₂ ⋙ q₂)
    {θ : U₂ ⥤ U₁} {τ : M₂ ⥤ M₁} {k : C₂ ⥤ C₁} {i : B₂ ⥤ B₁}
    (α : θ ⋙ π₁ ≅ π₂ ⋙ τ) (β : θ ⋙ ρ₁ ≅ ρ₂ ⋙ k) (c : τ ⋙ p₁ ≅ p₂ ⋙ i) (d : k ⋙ q₁ ≅ q₂ ⋙ i)
    (h : ∀ x, p₁.map (α.hom.app x) ≫ c.hom.app (π₂.obj x) ≫ i.map (e₂.hom.app x) =
      e₁.hom.app (θ.obj x) ≫ q₁.map (β.hom.app x) ≫ d.hom.app (ρ₂.obj x))
    (h₁ : (squareComparison π₁ ρ₁ p₁ q₁ e₁).IsEquivalence)
    (h₂ : (squareComparison π₂ ρ₂ p₂ q₂ e₂).IsEquivalence)
    (hd : (squareComparison k q₂ q₁ i d).IsEquivalence) :
    (squareComparison θ π₂ π₁ τ α).IsEquivalence := by
  have h₁' := squareComparison_symm_isEquivalence _ _ _ _ e₁ h₁
  have h₂' := squareComparison_symm_isEquivalence _ _ _ _ e₂ h₂
  -- the outer rectangle, pasted from the back face and the right face
  have o₁ := (isEquivalence_squareComparison_paste_iff ρ₂ π₂ q₂ p₂ e₂.symm k q₁ i d).2 h₂'
  -- the outer rectangle, pasted from the left face and the front face, has the same diagonal
  have o₂ := (isEquivalence_squareComparison_congr_top (ρ₂ ⋙ k) π₂ q₁ (p₂ ⋙ i)
    (pasteFiller ρ₂ π₂ q₂ p₂ e₂.symm k q₁ i d) (θ ⋙ ρ₁) β.symm).1 o₁
  refine (isEquivalence_squareComparison_paste_iff θ π₂ π₁ τ α ρ₁ q₁ p₁ e₁.symm).1 ?_
  refine (isEquivalence_squareComparison_iff_of_transfer (θ ⋙ ρ₁) π₂ q₁ (p₂ ⋙ i) _
    π₂ q₁ (τ ⋙ p₁) _ (𝟭 M₂) (𝟭 B₁) π₂.rightUnitor q₁.rightUnitor
    ((τ ⋙ p₁).leftUnitor ≪≫ c ≪≫ (p₂ ⋙ i).rightUnitor.symm) (fun x => ?_)).1 o₂
  have key : p₁.map (α.hom.app x) = e₁.hom.app (θ.obj x) ≫ q₁.map (β.hom.app x) ≫
      d.hom.app (ρ₂.obj x) ≫ i.map (e₂.inv.app x) ≫ c.inv.app (π₂.obj x) := by
    have hi : i.map (e₂.hom.app x) ≫ i.map (e₂.inv.app x) = 𝟙 _ := by
      rw [← i.map_comp, Iso.hom_inv_id_app, i.map_id]
    have hx := congrArg (· ≫ i.map (e₂.inv.app x) ≫ c.inv.app (π₂.obj x)) (h x)
    simp only [Category.assoc] at hx
    rw [reassoc_of% hi, Iso.hom_inv_id_app] at hx
    exact (Category.comp_id _).symm.trans hx
  have he : e₁.inv.app (θ.obj x) ≫ e₁.hom.app (θ.obj x) = 𝟙 _ := Iso.inv_hom_id_app _ _
  simp only [pasteFiller_hom_app, topIsoFiller_hom_app, Iso.symm_hom, Iso.symm_inv, key,
    Iso.trans_inv, NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.leftUnitor_inv_app, Functor.id_map, Functor.id_obj, Functor.comp_obj, Category.id_comp,
    Category.comp_id, Category.assoc, CategoryTheory.Functor.map_id]
  rw [reassoc_of% he]

end HodgeAtoms.Stack
