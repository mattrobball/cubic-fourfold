module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If `j : G ⟶ Z` is dominant and `q : Z ⟶ U` is separated with `j ≫ q` an isomorphism,
then `q` is an isomorphism. -/
theorem isIso_of_dominant_section {G Z U : Scheme} (j : G ⟶ Z) (q : Z ⟶ U)
    [IsSeparated q] [IsReduced Z] [IsDominant j] [IsIso (j ≫ q)] : IsIso q := by
  haveI : IsClosedImmersion j := IsClosedImmersion.of_comp j q
  have hcl : IsClosed (Set.range j) := j.isClosedEmbedding.isClosed_range
  have hd : Dense (Set.range j) := IsDominant.denseRange (f := j)
  have hsurj : Surjective j := ⟨by
    have hrange : Set.range j = Set.univ := by
      rw [← hcl.closure_eq, hd.closure_eq]
    exact Set.range_eq_univ.mp hrange⟩
  haveI : Surjective j := hsurj
  haveI : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  exact IsIso.of_isIso_comp_left j q

end HodgeAtoms
