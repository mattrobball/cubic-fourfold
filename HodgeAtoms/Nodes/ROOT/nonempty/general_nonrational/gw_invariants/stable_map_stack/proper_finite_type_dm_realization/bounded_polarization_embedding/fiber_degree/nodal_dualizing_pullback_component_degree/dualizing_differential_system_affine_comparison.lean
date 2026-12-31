module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.orientation_normalization_affine_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The comparison chosen by `local_orientation_comparison_exists` restricts on every
compatible pair of affine lci presentations to the normalized affine comparison
`affCompTheta`. -/
theorem local_orientation_comparison_eq_affCompTheta
    {S C : Scheme.{u}} (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    {A B : LCICurveChart f} (g : B.W ⟶ A.W) [Etale g] (hg : g ≫ A.e = B.e)
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (V : AffineLCIChartPresentation B (B := L) base)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ g)
    (lift : U.extension.Hom V.extension) :
    let θ := (local_orientation_comparison_exists f A B g hg).exists.choose;
    (Scheme.Modules.pullbackCongr hv).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp V.source g).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback V.source).mapIso θ =
      affCompTheta U V g hv lift := by
  classical
  let θ := (local_orientation_comparison_exists f A B g hg).exists.choose
  let θc := (chart_comparison_gluing f A B g hg).exists.choose
  have hθ_eq : θ = θc := by
    have h1 : IsNormalizedLCIChartComparison g hg θ :=
      (local_orientation_comparison_exists f A B g hg).exists.choose_spec
    have h2 : IsNormalizedLCIChartComparison g hg θc :=
      (chart_comparison_gluing f A B g hg).exists.choose_spec
    exact (chart_comparison_gluing f A B g hg).unique h1 h2
  have h := orientationNormalization_affineRestriction f A B g hg U V hv lift
  dsimp only at h
  have hθc_eq : (chart_comparison_gluing f A B g hg).exists.choose = θ := hθ_eq.symm
  rw [hθc_eq] at h
  exact h.symm.trans (inline_choose_eq_affCompTheta U V g hv lift)

end HodgeAtoms
