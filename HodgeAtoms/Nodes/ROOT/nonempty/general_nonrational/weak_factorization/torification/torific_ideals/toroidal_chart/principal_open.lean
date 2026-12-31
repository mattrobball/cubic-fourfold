module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Functions on a principal open subset
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The functions on a principal open subset of an affine scheme are the localization. -/
theorem isLocalization_away_appTop {X Y : Scheme.{0}} [IsAffine Y] (i : X ⟶ Y)
    [IsOpenImmersion i] (a : Γ(Y, ⊤)) (h : i ''ᵁ ⊤ = Y.basicOpen a) :
    let : Algebra Γ(Y, ⊤) Γ(X, ⊤) := i.appTop.hom.toAlgebra
    IsLocalization.Away a Γ(X, ⊤) := by
  let alg₁ : Algebra Γ(Y, ⊤) Γ(Y, i ''ᵁ ⊤) :=
    (Y.presheaf.map (homOfLE (le_top : i ''ᵁ ⊤ ≤ ⊤)).op).hom.toAlgebra
  let alg₂ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := i.appTop.hom.toAlgebra
  have h1 : IsLocalization.Away a Γ(Y, i ''ᵁ ⊤) :=
    (isAffineOpen_top Y).isLocalization_of_eq_basicOpen a (homOfLE le_top) h
  have h2 : Y.presheaf.map (homOfLE (le_top : i ''ᵁ ⊤ ≤ ⊤)).op ≫ (i.appIso ⊤).hom = i.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    exact i.appLE_eq_app
  exact IsLocalization.isLocalization_of_algEquiv (.powers a)
    (AlgEquiv.ofCommutes (i.appIso ⊤).commRingCatIsoToRingEquiv fun r =>
      ConcreteCategory.congr_hom h2 r)

end HodgeAtoms
