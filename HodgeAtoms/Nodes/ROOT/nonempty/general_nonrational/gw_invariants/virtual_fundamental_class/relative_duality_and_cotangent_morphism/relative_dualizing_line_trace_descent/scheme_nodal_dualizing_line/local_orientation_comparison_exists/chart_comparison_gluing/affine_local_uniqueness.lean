module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Equal normalization tests force the same pullback comparison on each compatible affine
source. -/
@[blueprint "chart_comparison_gluing.unique_on_affine"]
theorem chartComparisonGluingUnique_on_affine
    {S C : Scheme.{u}} (f : C ⟶ S)
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    (θ θ' : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B])
    (hθ : IsNormalizedLCIChartComparison r hr θ)
    (hθ' : IsNormalizedLCIChartComparison r hr θ')
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (V : AffineLCIChartPresentation B (B := L) base)
    (D : LCICurveChart f) (T : AffineLCIChartPresentation D (B := L) base)
    (s : D.W ⟶ B.W) [Etale s] (hs : s ≫ B.e = D.e)
    (hv : T.source ≫ s = V.source)
    (hr' : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
    (liftU : U.extension.Hom T.extension) (liftV : V.extension.Hom T.extension) :
    (Scheme.Modules.pullback V.source).mapIso θ =
      (Scheme.Modules.pullback V.source).mapIso θ' := by
  rw [IsNormalizedLCIChartComparison_eq] at hθ hθ'
  have h1 := hθ U V D T s hs hv hr' liftU liftV
  have h2 := hθ' U V D T s hs hv hr' liftU liftV
  have heq := h1.trans h2.symm
  let pfx := (Scheme.Modules.pullbackCongr hr').app Line[A] ≪≫
    ((Scheme.Modules.pullbackComp V.source r).app Line[A]).symm
  have hcomp' : pfx.hom ≫ (Scheme.Modules.pullback V.source).map θ.hom =
      pfx.hom ≫ (Scheme.Modules.pullback V.source).map θ'.hom := by
    simpa [pfx, Iso.trans_hom, Category.assoc, Functor.mapIso_hom] using
      congrArg Iso.hom heq
  have hhom : (Scheme.Modules.pullback V.source).map θ.hom =
      (Scheme.Modules.pullback V.source).map θ'.hom := by
    calc
      _ = 𝟙 _ ≫ (Scheme.Modules.pullback V.source).map θ.hom := by simp
      _ = pfx.inv ≫ (pfx.hom ≫ (Scheme.Modules.pullback V.source).map θ.hom) := by
        simp [Category.assoc]
      _ = pfx.inv ≫ (pfx.hom ≫ (Scheme.Modules.pullback V.source).map θ'.hom) :=
        congrArg (fun g => pfx.inv ≫ g) hcomp'
      _ = _ := by simp [Category.assoc]
  exact Iso.ext hhom

end HodgeAtoms
