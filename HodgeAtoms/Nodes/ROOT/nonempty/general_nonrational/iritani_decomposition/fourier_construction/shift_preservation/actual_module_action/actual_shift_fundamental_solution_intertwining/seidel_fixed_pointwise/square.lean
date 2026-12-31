module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Divisibility of integral homology classes passes through a commuting square. -/
theorem homologyMap_multiple_of_square {X Y Z W : TopCat.{0}}
    (f : X ⟶ Y) (p : Y ⟶ W) (π : X ⟶ Z)
    (h : ∃ b : Z ⟶ W, f ≫ p = π ≫ b)
    (z : Homology ℤ X 2) (u : Homology ℤ Z 2) (d : ℤ)
    (hd : homologyMap ℤ 2 π z = d • u) :
    ∃ w : Homology ℤ W 2, homologyMap ℤ 2 p (homologyMap ℤ 2 f z) = d • w := by
  obtain ⟨b, hb⟩ := h
  refine ⟨homologyMap ℤ 2 b u, ?_⟩
  change (homologyMap ℤ 2 p).comp (homologyMap ℤ 2 f) z = _
  rw [← homologyMap_comp, hb, homologyMap_comp, LinearMap.comp_apply, hd, map_zsmul]

end HodgeAtoms
