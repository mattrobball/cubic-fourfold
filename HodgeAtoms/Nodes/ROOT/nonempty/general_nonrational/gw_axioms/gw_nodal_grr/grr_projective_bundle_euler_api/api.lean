module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheafified tensor product functor `M ↦ M ⊗ N` agrees, as a functor, with the
monoidal tensor-right functor when the latter is read through the canonical identification of
the monoidal tensor product with the sheafification of the sectionwise tensor product. -/
def tensorProductRightFunctorNatIso (R : Sheaf J CommRingCat.{u})
    (N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    TauCeti.SheafOfModules.tensorProductRightFunctor R N ≅
      MonoidalCategory.tensorRight N :=
  NatIso.ofComponents
    (fun M => (M.tensorUnderlyingIso N).symm)
    (by
      intro M M' f
      let SF := PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
      have h := SheafOfModules.tensorUnderlyingIso_naturality
        (R := R) f (𝟙 N)
      have hF : (TauCeti.SheafOfModules.tensorProductRightFunctor R N).map f =
          SF.map (f.val ⊗ₘ 𝟙 N.val) := rfl
      have h' : (f ▷ N) ≫ (M'.tensorUnderlyingIso N).hom =
          (M.tensorUnderlyingIso N).hom ≫ SF.map (f.val ⊗ₘ 𝟙 N.val) := by
        simpa [SF] using h
      rw [hF]
      calc
        SF.map (f.val ⊗ₘ 𝟙 N.val) ≫ (M'.tensorUnderlyingIso N).inv
            = ((M.tensorUnderlyingIso N).inv ≫ (M.tensorUnderlyingIso N).hom) ≫
                SF.map (f.val ⊗ₘ 𝟙 N.val) ≫ (M'.tensorUnderlyingIso N).inv := by
                simp
        _ = (M.tensorUnderlyingIso N).inv ≫
              ((M.tensorUnderlyingIso N).hom ≫ SF.map (f.val ⊗ₘ 𝟙 N.val)) ≫
                (M'.tensorUnderlyingIso N).inv := by
                simp only [Category.assoc]
        _ = (M.tensorUnderlyingIso N).inv ≫
              ((f ▷ N) ≫ (M'.tensorUnderlyingIso N).hom) ≫
                (M'.tensorUnderlyingIso N).inv := by rw [← h']
        _ = (M.tensorUnderlyingIso N).inv ≫ (f ▷ N) := by simp)

end HodgeAtoms.Stack
