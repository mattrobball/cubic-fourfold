module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace HodgeAtoms

/-- An abstract monoidal square cancelling the tensorators and braidings in the derived
braiding argument for the native Zariski derived lift. -/
theorem monoidalFunctorTensoratorSquare
    {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory A] [BraidedCategory B]
    {L : A ⥤ B} [L.Monoidal]
    {X Y Z Z' : A} {P Q P' Q' S0 S1 : B}
    (sKM : X ⊗ Y ≅ Z) (sMK : Y ⊗ X ≅ Z')
    (qβ : Z ⟶ Z')
    (αK : L.obj X ⟶ P) (αM : L.obj Y ⟶ Q)
    (αKM : L.obj Z ⟶ P') (αMK : L.obj Z' ⟶ Q') [IsIso αMK]
    (rKM : P ⊗ Q ⟶ S0) (rMK : Q ⊗ P ⟶ S1)
    (mKM : S0 ⟶ P') (mMK : S1 ⟶ Q')
    (qβA : S0 ⟶ S1) (pβB : P' ⟶ Q')
    (hsource : sKM.hom ≫ qβ = (β_ X Y).hom ≫ sMK.hom)
    (hnat : L.map qβ ≫ αMK = αKM ≫ pβB)
    (hμKMQ : Functor.LaxMonoidal.μ L X Y ≫ L.map sKM.hom ≫ αKM =
      (αK ⊗ₘ αM) ≫ rKM ≫ mKM)
    (hμMKQ : Functor.LaxMonoidal.μ L Y X ≫ L.map sMK.hom ≫ αMK =
      (αM ⊗ₘ αK) ≫ rMK ≫ mMK)
    (hμ_braid : mKM ≫ pβB = qβA ≫ mMK)
    (htarget : rKM ≫ qβA = (β_ P Q).hom ≫ rMK) :
    μ L X Y ≫ L.map (β_ X Y).hom =
      (β_ (L.obj X) (L.obj Y)).hom ≫ μ L Y X := by
  apply (cancel_mono (L.map sMK.hom ≫ αMK)).mp
  rw [Category.assoc, ← Category.assoc (L.map (β_ X Y).hom), ← L.map_comp,
    ← hsource, L.map_comp, Category.assoc (L.map sKM.hom), hnat,
    ← Category.assoc (L.map sKM.hom), ← Category.assoc, hμKMQ,
    Category.assoc, Category.assoc, hμ_braid, ← Category.assoc rKM, htarget,
    Category.assoc (β_ P Q).hom, ← Category.assoc (αK ⊗ₘ αM),
    BraidedCategory.braiding_naturality, Category.assoc, ← hμMKQ, Category.assoc]

end HodgeAtoms
