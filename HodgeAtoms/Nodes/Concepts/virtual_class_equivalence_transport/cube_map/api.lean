module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import all HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D]
  {M₁ M₂ C₁ C₂ B₁ B₂ : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}

/-- The definition of `twoFiberProductCubeMap` as a lift. -/
theorem twoFiberProductCubeMap_def (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁) (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b) :
    twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d =
      twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c)
        (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) := by
  rfl

/-- The definition of `twoFiberProductCubeCell`. -/
theorem twoFiberProductCubeCell_def (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁) (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b) :
    twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d =
      (α_ (twoFiberProduct.fst p₂ q₂) m p₁) ≪≫ whiskerLeftIso (twoFiberProduct.fst p₂ q₂) e ≪≫
        (α_ (twoFiberProduct.fst p₂ q₂) p₂ b).symm ≪≫
        whiskerRightIso (twoFiberProduct.iso p₂ q₂) b ≪≫
        (α_ (twoFiberProduct.snd p₂ q₂) q₂ b) ≪≫
        whiskerLeftIso (twoFiberProduct.snd p₂ q₂) d.symm ≪≫
        (α_ (twoFiberProduct.snd p₂ q₂) c q₁).symm := by
  rfl

end HodgeAtoms.Stack
