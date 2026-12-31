module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

/-- The homogeneous-coordinate correspondence itself is a homeomorphism. -/
theorem projectiveLineCoordinateHomeomorph (n : ℕ) :
    ∃ e : Projectivization ℂ (CoordinateSpace n) ≃ₜ
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of ℂ)))),
      ∀ v, e v = projectivizationToComplexPoint v := by
  have hi : Function.Injective (projectivizationToComplexPoint (n := n)) := by
    let h := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
    intro x y hxy
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := h.surjective y
    apply congrArg h
    apply (standardProjectiveComplexPointMapBijective n).injective
    rw [standardProjectiveComplexPointMap_apply, standardProjectiveComplexPointMap_apply]
    exact congrArg (Point.map _) hxy
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective projectivizationToComplexPoint
      ⟨hi, surjective_projectivizationToComplexPoint (n := n)⟩)
    continuous_projectivizationToComplexPoint, fun _ => rfl⟩

end HodgeAtoms
