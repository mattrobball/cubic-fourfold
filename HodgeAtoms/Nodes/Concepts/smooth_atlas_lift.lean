module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Pasted 2-isomorphism `r ≫ f ≅ s ≫ v` in the bicategory of
`SchPseudofunctor`: whisker `er.symm` by `f`, then the associator, then `c`
whiskered with `cell`, then the inverse associator, then whisker `es` by `v`.
`F`, `ρ`, `τ` and `cell` are arbitrary; the intended use has `F` a 2-fibre
product. Inverse of `smoothAtlasLiftCell` at atlas inputs. -/
def chartSquareCell {T F B A S₀ : SchPseudofunctor.{u}}
    (c : T ⟶ F) (ρ : F ⟶ B) (τ : F ⟶ A) (f : B ⟶ S₀) (v : A ⟶ S₀)
    (r : T ⟶ B) (s : T ⟶ A)
    (cell : ρ ≫ f ≅ τ ≫ v) (er : c ≫ ρ ≅ r) (es : c ≫ τ ≅ s) :
    r ≫ f ≅ s ≫ v :=
  Bicategory.whiskerRightIso er.symm f ≪≫
    Bicategory.associator c ρ f ≪≫
      Bicategory.whiskerLeftIso c cell ≪≫
        (Bicategory.associator c τ v).symm ≪≫ Bicategory.whiskerRightIso es v



end HodgeAtoms.Stack
