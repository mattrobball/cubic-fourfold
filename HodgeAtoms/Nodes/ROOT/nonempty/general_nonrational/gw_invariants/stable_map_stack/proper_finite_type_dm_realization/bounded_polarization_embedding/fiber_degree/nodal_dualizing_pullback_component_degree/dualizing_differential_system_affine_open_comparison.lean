module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_split_node_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_identity_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_affine_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_etale_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- On an affine open `Spec L` of an étale chart `W` of the smooth locus, the normalized chart
comparison pulled back to `Spec L` is the affine conormal comparison of the split-node
presentation and the identity presentation. -/
theorem dualizing_differential_system_affine_open_comparison
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ]
    (A : SplitNodeChart ρ)
    {W : Scheme.{u}} (e : W ⟶ D) [Etale e] (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    (g : W ⟶ A.lciChart.W) [Etale g] (hg : g ≫ A.lciChart.e = e)
    {L : Type u} [CommRing L] [Algebra K L]
    [Algebra A.chartRing L] [IsScalarTower K A.chartRing L] [Algebra.Etale A.chartRing L]
    (j : Spec (CommRingCat.of L) ⟶ W) [IsOpenImmersion j]
    (hj : j ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (hAlg : CommRingCat.ofHom (algebraMap A.chartRing L) = Spec.preimage (j ≫ g)) :
    let B := identityDualizingChart ρ e he
    let U := SplitNodeChart.affinePresentationChoice A
    let V := identityDualizingChart_affinePresentationChoice e he j hj
    let hv : Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L)) ≫ U.source =
        V.source ≫ g := by
      have hUs := (A.affinePresentationChoice_spec).1
      have hVs := (identityDualizingChart_affinePresentationChoice_spec e he j hj).1
      rw [hUs, hVs, Category.comp_id, hAlg, Spec.map_preimage]
    let lift : U.extension.Hom V.extension :=
      (self_extension_map (R := K) (K := A.chartRing) (L := L)).comp
        (extension_to_self U.extension)
    (Scheme.Modules.pullbackCongr hv).app Line[A.lciChart] ≪≫
        ((Scheme.Modules.pullbackComp V.source g).app Line[A.lciChart]).symm ≪≫
        (Scheme.Modules.pullback V.source).mapIso
          (local_orientation_comparison_exists ρ A.lciChart B g hg).exists.choose =
      affCompTheta U V g hv lift := by
  classical
  let B := identityDualizingChart ρ e he
  let U := SplitNodeChart.affinePresentationChoice A
  let V := identityDualizingChart_affinePresentationChoice e he j hj
  have hUs := (A.affinePresentationChoice_spec).1
  have hVs := (identityDualizingChart_affinePresentationChoice_spec e he j hj).1
  let hv : Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L)) ≫ U.source =
      V.source ≫ g := by
    rw [hUs, hVs, Category.comp_id, hAlg, Spec.map_preimage]
  let lift : U.extension.Hom V.extension :=
    (self_extension_map (R := K) (K := A.chartRing) (L := L)).comp
      (extension_to_self U.extension)
  exact local_orientation_comparison_eq_affCompTheta
    (f := ρ) (A := A.lciChart) (B := B) (g := g) (hg := hg) U V hv lift

end HodgeAtoms
