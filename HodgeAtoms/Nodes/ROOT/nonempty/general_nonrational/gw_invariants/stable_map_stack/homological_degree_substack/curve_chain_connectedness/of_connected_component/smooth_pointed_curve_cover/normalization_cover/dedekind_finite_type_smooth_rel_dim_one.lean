module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.dedekind_finite_type_smooth_rel_dim_one.regular_finite_type_smooth

public meta import HodgeAtoms.Blueprint.Attr

public section


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.dedekind_finite_type_smooth_rel_dim_one"]
theorem dedekind_finite_type_smooth_rel_dim_one
    (B : Type) [CommRing B] [IsDedekindDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] (h : ¬ IsField B) :
    AlgebraicGeometry.SmoothOfRelativeDimension 1
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) := by
  have hdimB : ringKrullDim B = 1 := by
    apply eq_of_le_of_not_lt
    · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
      infer_instance
    · intro hlt
      have hzero : Ring.KrullDimLE 0 B :=
        Ring.krullDimLE_iff.mpr (Order.le_of_lt_succ hlt)
      exact h (Ring.KrullDimLE.isField_of_isDomain (R := B))
  let f := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
  have hsmooth : AlgebraicGeometry.Smooth f := regular_finite_type_smooth ℂ B
  have hdim : TopologicalSpace.dim (AlgebraicGeometry.Spec (CommRingCat.of B)) = 1 := by
    change TopologicalSpace.dim (PrimeSpectrum B) = 1
    rw [TopologicalSpace.dim, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdimB]
    rfl
  rw [← hdim]
  exact AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral f
