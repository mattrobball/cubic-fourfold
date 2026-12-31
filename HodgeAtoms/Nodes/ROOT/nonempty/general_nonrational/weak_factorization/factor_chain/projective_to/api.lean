module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A projective morphism over the base represents a projective stage. -/
theorem StageProjectiveTo.of_morphism {S : Scheme} {A T : Over S}
    {r : A.left.RationalMap T.left} (g : A.left ⟶ T.left)
    (hProj : IsGrothendieckProjective g) (hOver : g ≫ T.hom = A.hom)
    (hRat : r = g.toRationalMap) : StageProjectiveTo A T r :=
  ⟨g, hProj, hOver, hRat⟩

/-- Extract a projective morphism over the base representing the given rational map. -/
theorem StageProjectiveTo.exists_morphism {S : Scheme} {A T : Over S}
    {r : A.left.RationalMap T.left} (h : StageProjectiveTo A T r) :
    ∃ g : A.left ⟶ T.left,
      IsGrothendieckProjective g ∧ g ≫ T.hom = A.hom ∧ r = g.toRationalMap :=
  h

end HodgeAtoms
