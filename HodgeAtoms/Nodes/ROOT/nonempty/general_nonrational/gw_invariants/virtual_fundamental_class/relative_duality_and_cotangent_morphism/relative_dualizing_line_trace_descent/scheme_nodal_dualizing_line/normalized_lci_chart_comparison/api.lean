module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Unfolding equation for `IsNormalizedLCIChartComparison`: a comparison is normalized
iff on every compatible affine presentation it equals the ratio of the determinant
comparisons into a common smooth ambient presentation. -/
theorem IsNormalizedLCIChartComparison_eq
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W)
    (hrC : r ≫ A.e = B.e)
    (θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B]) :
    IsNormalizedLCIChartComparison r hrC θ =
    
      ∀ {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
        [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
        {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
        (U : AffineLCIChartPresentation A (B := K) base)
        (V : AffineLCIChartPresentation B (B := L) base)
        (D : LCICurveChart f) (T : AffineLCIChartPresentation D (B := L) base)
        (s : D.W ⟶ B.W) [Etale s] (hs : s ≫ B.e = D.e)
        (hv : T.source ≫ s = V.source)
        (hr : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
        (liftU : U.extension.Hom T.extension) (liftV : V.extension.Hom T.extension),
        let hId : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source = V.source := by
          rw [Algebra.algebraMap_self]
          change Spec.map (𝟙 (CommRingCat.of L)) ≫ V.source = V.source
          simp
        let comparisonUT :
            (Scheme.Modules.pullback
              (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).obj Line[A] ≅
              (Scheme.Modules.pullback T.source).obj Line[D] := by
          letI := A.smooth
          letI := D.smooth
          letI := U.smooth
          letI := T.smooth
          letI := U.ambientOpen
          letI := T.ambientOpen
          letI := U.sourceOpen
          letI := T.sourceOpen
          have hUT : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
              T.source ≫ (s ≫ r) := by rw [← Category.assoc, hv, hr]
          let normalized := affine_orientation_comparison base (s ≫ r) A.p D.p
            A.d D.d A.positive D.positive A.i D.i A.regular D.regular A.conormalRank D.conormalRank
            U.source T.source hUT U.extension T.extension U.ambient T.ambient U.overBase T.overBase
            U.cartesian T.cartesian liftU
          obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
            detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
          exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget conormalTarget
            detDiffSource detDiffTarget detConormalSource detConormalTarget).2.exists.choose
        let comparisonVT :
            (Scheme.Modules.pullback
              (Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source)).obj Line[B] ≅
              (Scheme.Modules.pullback T.source).obj Line[D] := by
          letI := B.smooth
          letI := D.smooth
          letI := V.smooth
          letI := T.smooth
          letI := V.ambientOpen
          letI := T.ambientOpen
          letI := V.sourceOpen
          letI := T.sourceOpen
          let normalized := affine_orientation_comparison base s B.p D.p
            B.d D.d B.positive D.positive B.i D.i B.regular D.regular B.conormalRank D.conormalRank
            V.source T.source (hId.trans hv.symm) V.extension T.extension V.ambient T.ambient
            V.overBase T.overBase V.cartesian T.cartesian liftV
          obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
            detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
          exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget conormalTarget
            detDiffSource detDiffTarget detConormalSource detConormalTarget).2.exists.choose
        (Scheme.Modules.pullbackCongr hr).app Line[A] ≪≫
          ((Scheme.Modules.pullbackComp V.source r).app Line[A]).symm ≪≫
          (Scheme.Modules.pullback V.source).mapIso θ =
        comparisonUT ≪≫ comparisonVT.symm ≪≫ (Scheme.Modules.pullbackCongr hId).app Line[B]
:= by
  rfl

end HodgeAtoms
