module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack









/-- Compare two three-arrow pastings on a total category. The middle objects
must agree, including their dependent test-site coordinates. -/
def normalPastedArrowsAgree {D : Type*} [Category* D]
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁ f₀ f₁ : D}
    (a : a₀ ⟶ a₁) (b : b₀ ⟶ b₁) (c : c₀ ⟶ c₁)
    (d : d₀ ⟶ d₁) (e : e₀ ⟶ e₁) (f : f₀ ⟶ f₁) : Prop :=
  ∃ (ab : a₁ = b₀) (bc : b₁ = c₀) (de : d₁ = e₀) (ef : e₁ = f₀),
    HEq (a ≫ eqToHom ab ≫ b ≫ eqToHom bc ≫ c)
      (d ≫ eqToHom de ≫ e ≫ eqToHom ef ≫ f)






end HodgeAtoms.Stack
