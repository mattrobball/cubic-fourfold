module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

open AlgebraicGeometry
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Complex singular cohomology vanishes above the real dimension by
comparison with the complexification of real de Rham cohomology. -/
theorem ordinaryCohomologyRing_vanish_above_dimension (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) [SmoothOfRelativeDimension n Y.over.hom]
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ) (hk : 2 * n < k) :
    x k = 0 := by
  let Z := ComplexPoint Y.over
  let I := 𝓘(ℝ, Fin n → ℂ)
  have : IsProper Y.over.hom := inferInstance
  have : T2Space Z := separated_analytic_points_t2 Y.over
  have : CompactSpace Z := proper_analytic_points_compact Y.over
  have h := (underlyingRealTangent n (Module.finrank_fin_fun ℂ) Z).2
  have : IsManifold I ∞ Z := h.1
  have : IsManifold I 2 Z := IsManifold.of_le (n := ∞) (by norm_num)
  have : Subsingleton (TauCeti.deRhamCohomology I Z k) :=
    TauCeti.subsingleton_deRhamCohomology_of_finrank_lt I Z (by rw [h.2.1]; exact hk)
  have : Subsingleton (TauCeti.complexDeRhamCohomology I Z k) :=
    (TauCeti.complexDeRhamCohomology.complexificationEquiv I k).surjective.subsingleton
  have hs := (integrationComparison_bijective_degrees (E := Fin n → ℂ) Z k).2.subsingleton
  exact @Subsingleton.elim _ hs (x k) 0

end HodgeAtoms
