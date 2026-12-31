module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.theta_identity_affine_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The differential identification of a smooth chart is the normalized
comparison to its identity chart followed by the identity chart's
identification. -/
@[blueprint "HodgeAtoms.theta_identity_square"]
theorem theta_identity_square {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus) :
    let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
    let θ := (local_orientation_comparison_exists f A IA (𝟙 A.W)
      (Category.id_comp A.e)).exists.choose
    θ.hom ≫ (Classical.choose (smoothChart_wedge_data f IA hA)).hom =
      (Scheme.Modules.pullbackId A.W).hom.app
        (localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank) ≫
        (Classical.choose (smoothChart_wedge_data f A hA)).hom := by
  intro IA θ
  refine hom_ext_of_pullback_eq_on_cover _ _ fun x => ?_
  obtain ⟨d⟩ := chartComparisonAffineLocalData_cover f A A (𝟙 A.W) (Category.id_comp A.e) x
  letI := d.commRingR
  letI := d.commRingL
  letI := d.algebraRL
  haveI := d.baseOpen
  haveI := d.V_sourceOpen
  haveI : Nontrivial d.L := by
    obtain ⟨p, _⟩ := d.point_mem_source
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
  have hsm : Algebra.Smooth d.R d.L :=
    affineChart_source_smooth_algebra A d.V (smoothChart_affine_source_smooth f A hA d.V)
  refine ⟨_, d.V.source, d.V_sourceOpen, d.point_mem_source, ?_⟩
  have h1 := (Scheme.Modules.pullback d.V.source).map_comp θ.hom
    (Classical.choose (smoothChart_wedge_data f IA hA)).hom
  have h2 := (Scheme.Modules.pullback d.V.source).map_comp
    ((Scheme.Modules.pullbackId A.W).hom.app
      (localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank))
    (Classical.choose (smoothChart_wedge_data f A hA)).hom
  exact h1.trans ((theta_identity_affine_square f A hA d.V hsm).trans h2.symm)

end HodgeAtoms
