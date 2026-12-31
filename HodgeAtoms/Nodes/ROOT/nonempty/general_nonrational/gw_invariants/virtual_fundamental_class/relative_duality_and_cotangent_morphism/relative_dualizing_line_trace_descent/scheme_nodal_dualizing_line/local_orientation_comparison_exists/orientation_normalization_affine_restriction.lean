module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The selected glued determinant comparison restricts to the affine comparison on every
compatible affine presentation and every ambient presentation lift. -/
@[blueprint "orientation_normalization_affine_restriction"]
theorem orientationNormalization_affineRestriction
    {S C : Scheme.{u}} (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    let θ := (chart_comparison_gluing f A B r hr).exists.choose
    ∀ {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
      [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
      {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
      (U : AffineLCIChartPresentation A (B := K) base)
      (V : AffineLCIChartPresentation B (B := L) base)
      (hv : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
      (lift : U.extension.Hom V.extension),
      let affineComparison :
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).obj Line[A] ≅
            (Scheme.Modules.pullback V.source).obj Line[B] := by
        letI := A.smooth
        letI := B.smooth
        letI := U.smooth
        letI := V.smooth
        letI := U.ambientOpen
        letI := V.ambientOpen
        letI := U.sourceOpen
        letI := V.sourceOpen
        let comparison := affine_orientation_comparison base r A.p B.p
          A.d B.d A.positive B.positive A.i B.i A.regular B.regular
          A.conormalRank B.conormalRank U.source V.source hv U.extension V.extension
          U.ambient V.ambient U.overBase V.overBase U.cartesian V.cartesian lift
        obtain ⟨rankA, rankB, diffA, conormalA, diffB, conormalB,
          detDiffA, detDiffB, detConormalA, detConormalB⟩ := comparison.1
        exact (@comparison.2 rankA rankB diffA conormalA diffB conormalB
          detDiffA detDiffB detConormalA detConormalB).2.exists.choose
      affineComparison =
        (Scheme.Modules.pullbackCongr hv).app Line[A] ≪≫
          ((Scheme.Modules.pullbackComp V.source r).app Line[A]).symm ≪≫
          (Scheme.Modules.pullback V.source).mapIso θ := by
  intro th R K L _ _ _ _ _ _ _ _ base _ U V hv lift affineComparison
  have hId : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source = V.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of L)) ≫ V.source = V.source
    simp
  have hIdT : V.source = Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source :=
    hId.symm
  have hVs : V.source ≫ 𝟙 B.W = V.source := by simp
  have hv2 : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source =
      V.source ≫ 𝟙 B.W :=
    hId.trans hVs.symm
  have hv12 : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
      V.source ≫ ((𝟙 B.W) ≫ r) := by
    rw [← Category.assoc, hVs, hv]
  have hsId : (𝟙 B.W) ≫ B.e = B.e := by simp
  have haff : affineComparison = affCompTheta U V r hv lift :=
    inline_choose_eq_affCompTheta U V r hv lift
  have hcomp : affCompTheta U V ((𝟙 B.W) ≫ r) hv12
        ((Algebra.Extension.Hom.id V.extension).comp lift) =
      affCompTheta U V r hv lift ≪≫
        (Scheme.Modules.pullbackCongr hIdT).app Line[B] ≪≫
        affCompTheta V V (𝟙 B.W) hv2 (Algebra.Extension.Hom.id V.extension) :=
    affCompTheta_comp U V V r (𝟙 B.W) hv hv2 hv12 hr hsId lift
      (Algebra.Extension.Hom.id V.extension)
  have hN : (Scheme.Modules.pullbackCongr hv).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp V.source r).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback V.source).mapIso
          ((chart_comparison_gluing f A B r hr).exists.choose) =
      affCompTheta U V ((𝟙 B.W) ≫ r) hv12
          ((Algebra.Extension.Hom.id V.extension).comp lift) ≪≫
        (affCompTheta V V (𝟙 B.W) hv2 (Algebra.Extension.Hom.id V.extension)).symm ≪≫
        (Scheme.Modules.pullbackCongr hId).app Line[B] := by
    have hspec0 := (chart_comparison_gluing f A B r hr).exists.choose_spec
    rw [IsNormalizedLCIChartComparison_eq] at hspec0
    have hspec := hspec0 U V B V (𝟙 B.W) hsId hVs hv
      ((Algebra.Extension.Hom.id V.extension).comp lift)
      (Algebra.Extension.Hom.id V.extension)
    rw [inline_choose_eq_affCompTheta] at hspec
    refine hspec.trans ?_
    exact congrArg₂ Iso.trans rfl (congrArg₂ Iso.trans
      (congrArg Iso.symm
        (inline_choose_eq_affCompTheta V V (𝟙 B.W) hv2
          (Algebra.Extension.Hom.id V.extension))) rfl)
    exact hv12
  have hcancel : (Scheme.Modules.pullbackCongr hIdT).app Line[B] ≪≫
        (Scheme.Modules.pullbackCongr hId).app Line[B] = Iso.refl _ := by
    have gen : ∀ {X Y : Scheme.{u}} {p q : X ⟶ Y} (h : p = q) (M : Y.Modules),
        (Scheme.Modules.pullbackCongr h).app M ≪≫
          (Scheme.Modules.pullbackCongr h.symm).app M = Iso.refl _ := by
      intro X Y p q h M
      cases h
      exact Iso.trans_refl _
    exact gen hIdT Line[B]
  have hmid : affCompTheta U V r hv lift =
      affCompTheta U V ((𝟙 B.W) ≫ r) hv12
          ((Algebra.Extension.Hom.id V.extension).comp lift) ≪≫
        (affCompTheta V V (𝟙 B.W) hv2 (Algebra.Extension.Hom.id V.extension)).symm ≪≫
        (Scheme.Modules.pullbackCongr hId).app Line[B] := by
    rw [hcomp]
    simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, hcancel, Iso.trans_refl]
  exact haff.trans (hmid.trans hN.symm)

end HodgeAtoms
