module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.dedekind_finite_type_smooth_rel_dim_one.regular_finite_type_smooth.regular_local_ring_smooth_at

public meta import HodgeAtoms.Blueprint.Attr

public section

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.dedekind_finite_type_smooth_rel_dim_one.regular_finite_type_smooth"]
theorem regular_finite_type_smooth
    (k B : Type) [Field k] [CharZero k] [CommRing B] [IsRegularRing B]
    [Algebra k B] [Algebra.FiniteType k B] :
    AlgebraicGeometry.Smooth
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  have hfp : Algebra.FinitePresentation k B :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := B)).mp inferInstance
  have hformally : Algebra.FormallySmooth k B := by
    rw [← Algebra.smoothLocus_eq_univ_iff]
    apply Set.eq_univ_iff_forall.mpr
    rintro ⟨p⟩
    exact regular_local_ring_smooth_at k B p
      (IsRegularRing.isRegularLocalRing_localization p)
  have hsmooth : Algebra.Smooth k B := by
    rw [Algebra.smooth_iff]
    exact ⟨hformally, hfp⟩
  exact (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr hsmooth)
