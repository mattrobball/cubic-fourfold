module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- The elements of a base ring whose images are a fixed factor times elements of a subring form an ideal if the subring contains all constants. -/
theorem coneSpecialization_divisionSpan {R B : Type} [CommRing R] [CommRing B]
    (ι : R →+* B) (U : Subring B) (hc : ∀ a, ι a ∈ U) (d : B) (G : Set R)
    (h : ∀ a ∈ G, ∃ y ∈ U, d * y = ι a) :
    ∀ a ∈ Ideal.span G, ∃ y ∈ U, d * y = ι a := by
  intro a ha
  refine Submodule.span_induction (p := fun a _ => ∃ y ∈ U, d * y = ι a) h ?_ ?_ ?_ ha
  · exact ⟨0, U.zero_mem, by simp⟩
  · rintro a b _ _ ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
    exact ⟨y + z, U.add_mem hy hz, by rw [mul_add, ey, ez, map_add]⟩
  · rintro r a _ ⟨y, hy, ey⟩
    exact ⟨ι r * y, U.mul_mem (hc r) hy, by rw [mul_left_comm, ey, smul_eq_mul, map_mul]⟩

end HodgeAtoms.Stack
