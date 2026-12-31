module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover"]
theorem smoothPointedCurveCover
    (D : Over (Spec (CommRingCat.of ℂ)))
    (h_affine : IsAffine D.left)
    (h_integral : IsIntegral D.left)
    (h_locally_finite_type : LocallyOfFiniteType D.hom)
    (h_quasi_compact : QuasiCompact D.hom)
    (h_dimension : topologicalKrullDim D.left = 1)
    (d_a d_b : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ D) :
    ∃ B : Over (Spec (CommRingCat.of ℂ)),
      IsAffine B.left ∧ IsIntegral B.left ∧ LocallyOfFiniteType B.hom ∧
      QuasiCompact B.hom ∧ SmoothOfRelativeDimension 1 B.hom ∧
      ∃ ν : B ⟶ D, IsFinite ν.left ∧ Function.Surjective ν.left ∧
        ∃ p q : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B,
          p ≫ ν = d_a ∧ q ≫ ν = d_b := by
  obtain ⟨B, hB_affine, hB_integral, hB_locally_finite_type, hB_quasi_compact,
    hB_smooth, ν, hν_finite, hν_surjective⟩ :=
    affine_integral_curve_normalization_cover D h_affine h_integral
      h_locally_finite_type h_quasi_compact h_dimension
  obtain ⟨p, hp⟩ := finite_surjective_complex_point_lift ν hν_finite
    hν_surjective d_a
  obtain ⟨q, hq⟩ := finite_surjective_complex_point_lift ν hν_finite
    hν_surjective d_b
  exact ⟨B, hB_affine, hB_integral, hB_locally_finite_type, hB_quasi_compact,
    hB_smooth, ν, hν_finite, hν_surjective, p, q, hp, hq⟩

end HodgeAtoms.ConnectedCurveChain

end
