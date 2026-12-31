module
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public section
open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Evaluate the pasted comparison on a chart pullback. -/
theorem bigJFixed_chart_square {C : Type 1} [Category.{0} C]
    {B Z T X M : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : B ⟶ Z) (p : T ⟶ Z) (j : B ⟶ X) (i : Z ⟶ M) (g : X ⟶ M)
    (e : j ≫ g ≅ q ≫ i) :
    ∃ h : (twoFiberProduct.fst q p ≫ j) ≫ g ≅ twoFiberProduct.snd q p ≫ p ≫ i,
      ∀ (V : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct q p).obj V),
        (h.hom.as.app V).toNatTrans.app x =
          (e.hom.as.app V).toNatTrans.app x.fst ≫ (i.app V).toFunctor.map x.iso.hom := by
  refine ⟨(α_ _ _ _) ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (twoFiberProduct.iso q p) i ≪≫ (α_ _ _ _), ?_⟩
  intro V x
  change 𝟙 _ ≫ (e.hom.as.app V).toNatTrans.app x.fst ≫ 𝟙 _ ≫
    (i.app V).toFunctor.map x.iso.hom ≫ 𝟙 _ = _
  simp
end HodgeAtoms
