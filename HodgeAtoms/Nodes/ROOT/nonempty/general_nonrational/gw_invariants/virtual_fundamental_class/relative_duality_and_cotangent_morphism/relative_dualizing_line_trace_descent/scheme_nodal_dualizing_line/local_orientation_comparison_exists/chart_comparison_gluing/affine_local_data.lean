module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Compatible affine comparison data around a point of the target chart. -/
@[blueprint "chart_comparison_gluing.affine_local_data"]
structure ChartComparisonAffineLocalData
    {S C : Scheme.{u}} {f : C ⟶ S} (A B : LCICurveChart f)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) (x : B.W) where
  R : Type u
  [commRingR : CommRing R]
  K : Type u
  [commRingK : CommRing K]
  L : Type u
  [commRingL : CommRing L]
  [algebraRK : Algebra R K]
  [algebraRL : Algebra R L]
  [algebraKL : Algebra K L]
  [scalarTower : IsScalarTower R K L]
  [etaleKL : Algebra.Etale K L]
  base : Spec (CommRingCat.of R) ⟶ S
  [baseOpen : IsOpenImmersion base]
  U : AffineLCIChartPresentation A (B := K) base
  V : AffineLCIChartPresentation B (B := L) base
  [V_sourceOpen : IsOpenImmersion V.source]
  D : LCICurveChart f
  T : AffineLCIChartPresentation D (B := L) base
  s : D.W ⟶ B.W
  [etaleS : Etale s]
  hs : s ≫ B.e = D.e
  hv : T.source ≫ s = V.source
  hr_source : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
    V.source ≫ r
  liftU : U.extension.Hom T.extension
  liftV : V.extension.Hom T.extension
  point_mem_source : x ∈ V.source.opensRange

end HodgeAtoms
