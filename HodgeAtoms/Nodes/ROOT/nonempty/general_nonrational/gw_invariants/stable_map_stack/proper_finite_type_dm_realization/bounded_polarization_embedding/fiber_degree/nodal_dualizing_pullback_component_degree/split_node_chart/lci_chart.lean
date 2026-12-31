module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.principal_regular_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.regular_equation
import Hironaka.Scheme.BlowUp.CoordinateSubspace.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The ambient surface of a split node chart is smooth of relative dimension two over the field. -/
theorem SplitNodeChart.smooth_ambient {K : Type u} [Field K] {D : Scheme.{u}}
    {ρ : D ⟶ Spec (CommRingCat.of K)} (A : SplitNodeChart ρ) :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K)))) := by
  have hE : Etale (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hA : SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K)))) :=
    CoordinateSubspace.smoothOfRelativeDimension_Spec_map_algebraMap_mvPolynomial K 2
  have h : SmoothOfRelativeDimension (0 + 2)
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K)))) := inferInstance
  exact h

/-- A split node chart is a local complete intersection chart of virtual dimension one: a
hypersurface in a smooth surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.lci_chart"]
noncomputable abbrev SplitNodeChart.lciChart {K : Type u} [Field K] {D : Scheme.{u}}
    {ρ : D ⟶ Spec (CommRingCat.of K)} (A : SplitNodeChart ρ) : LCICurveChart ρ where
  W := Spec (CommRingCat.of A.chartRing)
  e := A.toCurve
  etale := A.etale_toCurve
  P := Spec (CommRingCat.of A.ambientRing)
  p := Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K)))
  d := 2
  positive := one_le_two
  smooth := A.smooth_ambient
  i := Spec.map (CommRingCat.ofHom A.restrict)
  regular := (principal_regular_chart A.restrict A.restrict_surjective _
    A.isSMulRegular_equation A.ker_restrict).choose
  comm := A.toCurve_comp.symm
  conormalRank := (principal_regular_chart A.restrict A.restrict_surjective _
    A.isSMulRegular_equation A.ker_restrict).choose_spec

end HodgeAtoms
