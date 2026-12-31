module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack










/-- Equality of two transported scalar squares in the target total category.
The base identifications are the component's specified changes of test. -/
def transportedScalarSquareAgrees {D : Type*} [Category* D]
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁ f₀ f₁ g₀ g₁ : D}
    (a : a₀ ⟶ a₁) (b : b₀ ⟶ b₁) (c : c₀ ⟶ c₁)
    (d : d₀ ⟶ d₁) (e : e₀ ⟶ e₁) (f : f₀ ⟶ f₁) (g : g₀ ⟶ g₁) : Prop :=
  ∃ (ab : a₁ = b₀) (bc : b₁ = c₀) (de : d₁ = e₀) (ef : e₁ = f₀) (fg : f₁ = g₀),
    HEq (a ≫ eqToHom ab ≫ b ≫ eqToHom bc ≫ c)
      (d ≫ eqToHom de ≫ e ≫ eqToHom ef ≫ f ≫ eqToHom fg ≫ g)





end HodgeAtoms.Stack
