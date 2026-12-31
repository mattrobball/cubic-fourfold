module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing

public section

universe u

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Sheafification transports a presheaf pairing to the unit presheaf to a pairing of the
sheafified modules to the unit sheaf, as the composite of the monoidal tensorator, the
sheafification of the original pairing, and the forward map of the canonical comparison iso
from the sheafification of the unit presheaf to the unit sheaf. -/
@[blueprint "determinant_dual_pairing_sheafification"]
theorem sheafification_of_presheaf_pairing
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (A B : PresheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R).obj)
    (φ : A ⊗ B ⟶ PresheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R).obj) :
    let S := PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
    letI : MonoidalCategory
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) :=
      TauCeti.SheafOfModules.monoidalCategory R
    ∃ ψ : S.obj A ⊗ S.obj B ⟶
        SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R),
      ψ = Functor.LaxMonoidal.μ S A B ≫ S.map φ ≫
        (TauCeti.SheafOfModules.sheafificationIso
          (TauCeti.SheafOfModules.ringCatSheaf R)
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom := by
  let S := PresheafOfModules.sheafification
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  letI : MonoidalCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalCategory R
  letI : S.Monoidal := TauCeti.SheafOfModules.sheafificationMonoidal R
  exact ⟨Functor.LaxMonoidal.μ S A B ≫ S.map φ ≫
    (TauCeti.SheafOfModules.sheafificationIso
      (TauCeti.SheafOfModules.ringCatSheaf R)
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom, rfl⟩

end HodgeAtoms
