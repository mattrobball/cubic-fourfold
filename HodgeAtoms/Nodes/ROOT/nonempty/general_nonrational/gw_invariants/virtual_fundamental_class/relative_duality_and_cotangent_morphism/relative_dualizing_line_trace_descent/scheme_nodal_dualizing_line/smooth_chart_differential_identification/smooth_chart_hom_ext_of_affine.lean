module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Two morphisms of sheaves of modules on a smooth chart source are equal if
their pullbacks along the source of every affine presentation compatible with
a presentation of the target chart are equal. -/
@[blueprint "HodgeAtoms.smooth_chart_hom_ext_of_affine"]
theorem smooth_chart_hom_ext_of_affine
    {S C : Scheme.{u}} (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (A B : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    (hB : ∀ x : B.W, B.e x ∈ f.smoothLocus)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    {M N : B.W.Modules} (a b : M ⟶ N)
    (haff : ∀ {R K L : Type u} [CommRing R] [CommRing K]
      [CommRing L] [Algebra R K] [Algebra R L] [Algebra K L]
      [IsScalarTower R K L] [Algebra.Etale K L] [Nontrivial K] [Nontrivial L]
      {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
      (U : AffineLCIChartPresentation A (B := K) base)
      (V : AffineLCIChartPresentation B (B := L) base)
      (hU : Algebra.Smooth R K) (hV : Algebra.Smooth R L)
      (hcomp : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
        V.source ≫ r),
      (Scheme.Modules.pullback V.source).map a =
        (Scheme.Modules.pullback V.source).map b) :
    a = b := by
  classical
  refine hom_ext_of_pullback_eq_on_cover a b fun x => ?_
  obtain ⟨d⟩ := chartComparisonAffineLocalData_cover f A B r hr x
  letI := d.commRingR
  letI := d.commRingK
  letI := d.commRingL
  letI := d.algebraRK
  letI := d.algebraRL
  letI := d.algebraKL
  letI := d.scalarTower
  letI := d.etaleKL
  haveI := d.baseOpen
  haveI := d.V_sourceOpen
  haveI : Nontrivial d.L := by
    obtain ⟨p, _⟩ := d.point_mem_source
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
  haveI : Nontrivial d.K := by
    refine nontrivial_of_ne (0 : d.K) (1 : d.K) ?_
    intro h
    have h' : (0 : d.L) = 1 := by
      have hK := congrArg (algebraMap d.K d.L) h
      simpa using hK
    obtain ⟨u, v, huv⟩ := exists_pair_ne d.L
    apply huv
    calc u = u * 1 := (mul_one u).symm
      _ = u * 0 := by rw [← h']
      _ = 0 := mul_zero u
      _ = v * 0 := (mul_zero v).symm
      _ = v * 1 := by rw [← h']
      _ = v := mul_one v
  have hU : Algebra.Smooth d.R d.K :=
    affineChart_source_smooth_algebra A d.U (smoothChart_affine_source_smooth f A hA d.U)
  have hV : Algebra.Smooth d.R d.L :=
    affineChart_source_smooth_algebra B d.V (smoothChart_affine_source_smooth f B hB d.V)
  exact ⟨_, d.V.source, d.V_sourceOpen, d.point_mem_source,
    haff (U := d.U) (V := d.V) hU hV d.hr_source⟩

end HodgeAtoms
