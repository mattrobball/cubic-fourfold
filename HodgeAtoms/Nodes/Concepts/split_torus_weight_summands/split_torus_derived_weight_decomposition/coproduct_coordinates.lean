module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

open CategoryTheory Limits CoproductsFromFiniteFiltered
namespace HodgeAtoms

universe w

attribute [local instance] IsFiltered.isConnected

/-- In a Grothendieck abelian category, maps into a coproduct of copies
of one object are detected by their individual coefficients. -/
theorem coproduct_coefficient_ext {C : Type*} [Category* C] [Abelian C]
    [IsGrothendieckAbelian.{w} C] {I : Type w} [DecidableEq I] [HasProductsOfShape I C]
    {X T : C} (j : I → (X ⟶ T)) (hj : IsColimit (Cofan.mk T j))
    (p : I → (T ⟶ X)) (hp : ∀ i k, j i ≫ p k = if i = k then 𝟙 X else 0)
    {W : C} (f g : W ⟶ T) (h : ∀ k, f ≫ p k = g ≫ p k) : f = g := by
  let F := fun _ : I => X
  let e := (coproductIsCoproduct F).coconePointUniqueUpToIso hj
  have he (i : I) : Sigma.ι F i ≫ e.hom = j i :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct F) hj (Discrete.mk i)
  let b := Pi.lift (f := F) p
  let c := finiteSubcoproductsCocone F
  let a := c.ι ≫ (Functor.const _).map (e.hom ≫ b)
  have ha (S : Finset (Discrete I)) : Mono (a.app S) := by
    let Y : S → C := fun _ => X
    let r : ∏ᶜ F ⟶ ∐ Y := ∑ i : S, Pi.π F i.val.as ≫ Sigma.ι Y i
    have hr : a.app S ≫ r = 𝟙 (∐ Y) := by
      refine Sigma.hom_ext _ _ fun i => ?_
      have hi : Sigma.ι Y i ≫ a.app S = j i.val.as ≫ b := by
        change Sigma.ι Y i ≫ (Sigma.desc (f := Y) (fun k => Sigma.ι F k.val.as)) ≫ e.hom ≫ b = _
        rw [Sigma.ι_comp_desc_assoc, ← Category.assoc, he]
      erw [← Category.assoc, hi, Category.comp_id]
      unfold r b
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [Category.assoc, Pi.lift_comp_π_assoc, ← Category.assoc, hp, ite_eq_left rfl]
        erw [Category.id_comp]
        rfl
      · intro k _ hk
        have hne : i.val.as ≠ k.val.as := fun heq =>
          hk (Subtype.ext (Discrete.ext heq.symm))
        rw [Category.assoc, Pi.lift_comp_π_assoc, ← Category.assoc, hp, ite_eq_right hne, zero_comp]
      · simp
    exact SplitMono.mono ⟨r, hr⟩
  have : Mono a := NatTrans.mono_of_mono_app a
  have : Mono (e.hom ≫ b) := colim.map_mono' a (isColimitFiniteSubproductsCocone F)
    (isColimitConstCocone (Finset (Discrete I)) (∏ᶜ F)) (e.hom ≫ b) (fun i => (Category.comp_id (a.app i)).symm)
  apply (cancel_mono e.inv).mp
  apply (cancel_mono (e.hom ≫ b)).mp
  rw [Category.assoc, Category.assoc g, e.inv_hom_id_assoc]
  unfold b
  apply Pi.hom_ext
  intro i
  erw [Category.assoc, Category.assoc, limit.lift_π]
  exact h i

end HodgeAtoms
