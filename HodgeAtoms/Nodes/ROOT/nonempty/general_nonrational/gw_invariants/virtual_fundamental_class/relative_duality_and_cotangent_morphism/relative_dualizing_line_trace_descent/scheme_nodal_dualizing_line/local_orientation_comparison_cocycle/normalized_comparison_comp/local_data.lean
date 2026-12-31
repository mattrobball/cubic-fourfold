module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Affine data around a point `x` of `D.W` adapted to two composable étale chart maps
`s : D.W ⟶ B.W` and `r : B.W ⟶ A.W`: affine presentations of `A`, `B`, `D` over one affine
open of the base, compatible with `r` and `s` through étale ring maps `K → M → L`; a test chart
`DB` over `B` with a presentation over `M` receiving lifts from the presentations of `A` and `B`;
and a test chart `E` over `D` with a presentation over `L` receiving lifts from all three. -/
@[blueprint "normalized_chart_comparison_comp.local_data"]
structure NormalizedCompositeLocalData
    {S C : Scheme.{u}} {f : C ⟶ S} (A B D : LCICurveChart f)
    (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) (x : D.W) where
  R : Type u
  [commRingR : CommRing R]
  K : Type u
  [commRingK : CommRing K]
  M : Type u
  [commRingM : CommRing M]
  L : Type u
  [commRingL : CommRing L]
  [algebraRK : Algebra R K]
  [algebraRM : Algebra R M]
  [algebraRL : Algebra R L]
  [algebraKM : Algebra K M]
  [algebraKL : Algebra K L]
  [algebraML : Algebra M L]
  [towerRKM : IsScalarTower R K M]
  [towerRKL : IsScalarTower R K L]
  [towerRML : IsScalarTower R M L]
  [towerKML : IsScalarTower K M L]
  [etaleKM : Algebra.Etale K M]
  [etaleML : Algebra.Etale M L]
  base : Spec (CommRingCat.of R) ⟶ S
  [baseOpen : IsOpenImmersion base]
  /-- The affine presentation of . -/
  UA : AffineLCIChartPresentation A (B := K) base
  /-- The affine presentation of . -/
  UB : AffineLCIChartPresentation B (B := M) base
  /-- The affine presentation of , whose image contains . -/
  V : AffineLCIChartPresentation D (B := L) base
  hAB : Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ UA.source = UB.source ≫ r
  hBD : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ UB.source = V.source ≫ s
  /-- The test chart for the comparison along . -/
  DB : LCICurveChart f
  TB : AffineLCIChartPresentation DB (B := M) base
  sB : DB.W ⟶ B.W
  [etaleSB : Etale sB]
  hsB : sB ≫ B.e = DB.e
  hvB : TB.source ≫ sB = UB.source
  liftAB : UA.extension.Hom TB.extension
  liftBB : UB.extension.Hom TB.extension
  /-- The common test chart for the comparisons along  and . -/
  E : LCICurveChart f
  T : AffineLCIChartPresentation E (B := L) base
  t : E.W ⟶ D.W
  [etaleT : Etale t]
  ht : t ≫ D.e = E.e
  hvT : T.source ≫ t = V.source
  liftAT : UA.extension.Hom T.extension
  liftBT : UB.extension.Hom T.extension
  liftDT : V.extension.Hom T.extension
  point_mem : x ∈ Set.range V.source.base

attribute [instance] NormalizedCompositeLocalData.commRingR NormalizedCompositeLocalData.commRingK NormalizedCompositeLocalData.commRingM NormalizedCompositeLocalData.commRingL NormalizedCompositeLocalData.algebraRK NormalizedCompositeLocalData.algebraRM NormalizedCompositeLocalData.algebraRL NormalizedCompositeLocalData.algebraKM NormalizedCompositeLocalData.algebraKL NormalizedCompositeLocalData.algebraML
attribute [instance] NormalizedCompositeLocalData.towerRKM NormalizedCompositeLocalData.towerRKL NormalizedCompositeLocalData.towerRML NormalizedCompositeLocalData.towerKML NormalizedCompositeLocalData.etaleKM NormalizedCompositeLocalData.etaleML NormalizedCompositeLocalData.baseOpen NormalizedCompositeLocalData.etaleSB NormalizedCompositeLocalData.etaleT

end HodgeAtoms
