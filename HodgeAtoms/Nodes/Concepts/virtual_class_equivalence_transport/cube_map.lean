module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D]
  {M₁ M₂ C₁ C₂ B₁ B₂ : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}

/-- The gluing cell of `twoFiberProductCubeMap`. -/
def twoFiberProductCubeCell (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁) (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b) :
    (twoFiberProduct.fst p₂ q₂ ≫ m) ≫ p₁ ≅ (twoFiberProduct.snd p₂ q₂ ≫ c) ≫ q₁ :=
  (α_ (twoFiberProduct.fst p₂ q₂) m p₁) ≪≫ whiskerLeftIso (twoFiberProduct.fst p₂ q₂) e ≪≫
    (α_ (twoFiberProduct.fst p₂ q₂) p₂ b).symm ≪≫ whiskerRightIso (twoFiberProduct.iso p₂ q₂) b ≪≫
    (α_ (twoFiberProduct.snd p₂ q₂) q₂ b) ≪≫
    whiskerLeftIso (twoFiberProduct.snd p₂ q₂) d.symm ≪≫
    (α_ (twoFiberProduct.snd p₂ q₂) c q₁).symm

/-- The map of 2-fibre products induced by maps of the three factors and two cells. -/
def twoFiberProductCubeMap (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁) (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b) :
    twoFiberProduct p₂ q₂ ⟶ twoFiberProduct p₁ q₁ :=
  twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)

end HodgeAtoms.Stack
