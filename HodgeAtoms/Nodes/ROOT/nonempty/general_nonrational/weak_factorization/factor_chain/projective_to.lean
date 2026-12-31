module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The rational map `r : A ⇢ T` over `S` is the rational map of a projective morphism `A ⟶ T`
over `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to"]
def StageProjectiveTo {S : Scheme} (A T : Over S) (r : A.left.RationalMap T.left) : Prop :=
  ∃ g : A.left ⟶ T.left,
    IsGrothendieckProjective g ∧ g ≫ T.hom = A.hom ∧ r = g.toRationalMap

end HodgeAtoms
