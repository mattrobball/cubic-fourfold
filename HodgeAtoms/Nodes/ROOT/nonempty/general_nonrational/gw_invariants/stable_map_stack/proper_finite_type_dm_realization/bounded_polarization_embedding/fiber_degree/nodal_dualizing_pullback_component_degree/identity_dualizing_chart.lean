module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A scheme étale over the smooth locus of a nodal family is smooth of relative dimension one over
the base. -/
theorem smoothOfRelativeDimension_one_of_mem_smoothLocus {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] {W : Scheme.{u}} (e : W ⟶ C) [Etale e]
    (he : ∀ x : W, e x ∈ f.smoothLocus) : SmoothOfRelativeDimension 1 (e ≫ f) := by
  let V := f.smoothLocus
  have hr : Set.range e ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact he x
  let g := IsOpenImmersion.lift V.ι e hr
  have hg : g ≫ V.ι = e := IsOpenImmersion.lift_fac V.ι e hr
  have : Etale (g ≫ V.ι) := by rwa [hg]
  have : Etale g := Etale.of_comp g V.ι
  have : SmoothOfRelativeDimension 1 (V.ι ≫ f) := (smoothLocus_identityChartData f).1
  have hs := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp 1 g (V.ι ≫ f)
  rwa [← Category.assoc, hg] at hs

/-- A scheme étale over the smooth locus of a nodal family, regarded as a local complete
intersection chart that is its own ambient scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart"]
noncomputable abbrev identityDualizingChart {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] {W : Scheme.{u}} (e : W ⟶ C) [Etale e]
    (he : ∀ x : W, e x ∈ f.smoothLocus) : LCICurveChart f where
  W := W
  e := e
  etale := inferInstance
  P := W
  p := e ≫ f
  d := 1
  positive := le_rfl
  smooth := smoothOfRelativeDimension_one_of_mem_smoothLocus f e he
  i := 𝟙 W
  regular := (id_conormal_rank_zero W).choose
  comm := Category.id_comp _
  conormalRank := (id_conormal_rank_zero W).choose_spec

end HodgeAtoms
