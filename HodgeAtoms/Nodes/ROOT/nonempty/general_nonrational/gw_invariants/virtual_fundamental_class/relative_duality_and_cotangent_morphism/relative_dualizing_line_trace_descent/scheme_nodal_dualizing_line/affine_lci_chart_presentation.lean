module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- An affine restriction of an lci chart over a specified affine open of the base. -/
@[blueprint "affine_lci_chart_presentation"]
structure AffineLCIChartPresentation {S C : Scheme.{u}} {f : C ⟶ S}
    (A : LCICurveChart f) {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (base : Spec (CommRingCat.of R) ⟶ S) where
  extension : Algebra.Extension.{u} R B
  smooth : Algebra.Smooth R extension.Ring
  ambient : Spec (CommRingCat.of extension.Ring) ⟶ A.P
  ambientOpen : IsOpenImmersion ambient
  source : Spec (CommRingCat.of B) ⟶ A.W
  sourceOpen : IsOpenImmersion source
  overBase : ambient ≫ A.p =
    Spec.map (CommRingCat.ofHom (algebraMap R extension.Ring)) ≫ base
  cartesian : IsPullback source (Spec.map (CommRingCat.ofHom (algebraMap extension.Ring B))) A.i ambient

end HodgeAtoms
