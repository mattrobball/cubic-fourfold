module

public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import all HodgeAtoms.Nodes.Concepts.smooth_atlas_lift

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for the pasted 2-isomorphism `chartSquareCell`. -/
theorem chartSquareCell_eq {T F B A S₀ : SchPseudofunctor.{u}}
    (c : T ⟶ F) (ρ : F ⟶ B) (τ : F ⟶ A) (f : B ⟶ S₀) (v : A ⟶ S₀)
    (r : T ⟶ B) (s : T ⟶ A)
    (cell : ρ ≫ f ≅ τ ≫ v) (er : c ≫ ρ ≅ r) (es : c ≫ τ ≅ s) :
    chartSquareCell c ρ τ f v r s cell er es =
      Bicategory.whiskerRightIso er.symm f ≪≫
        Bicategory.associator c ρ f ≪≫
          Bicategory.whiskerLeftIso c cell ≪≫
            (Bicategory.associator c τ v).symm ≪≫
              Bicategory.whiskerRightIso es v := by
  rfl

end HodgeAtoms.Stack
