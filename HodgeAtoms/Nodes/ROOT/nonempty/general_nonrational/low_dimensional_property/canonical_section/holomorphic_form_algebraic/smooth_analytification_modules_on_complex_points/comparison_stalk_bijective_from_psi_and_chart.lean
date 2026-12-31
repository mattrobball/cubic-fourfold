module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.psi_local_biholomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.holomorphic_stalk_surjective_from_etale_chart
public import Oka.Analytification.GAGA.SheafAnalytification
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Oka.ComplexSpace
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Oka.Analytification.PresentationFlatness
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import Oka.Analytification.PresentationStalk
import Oka.Analytification.GAGA.ClosedImmersion
import Oka.Analytification.GAGA.OpenImmersion
import Oka.Analytification.GAGA.CohomologyComparisonLinear
import Oka.Polynomial
import Oka.Analytification.AffineSpace
import Oka.Analytification.FlatnessAtAPoint
import TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import Mathlib.Geometry.RingedSpace.Stalks
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.MvPolynomial.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Restrict
import Oka.AnalyticSpace.ChartSections
import Oka.Analytification.UniversalProperty
import Hironaka.Manifold.BlowUp.Transform.OrderAlong
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_c_linear

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped Topology Manifold ContDiff

attribute [local instance] overSpecAlgebra

namespace HodgeAtoms

private theorem comparisonStalkHvalAux
    {Y : Over (Spec (CommRingCat.of ℂ))} {m : ℕ} [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) (V : Y.left.Opens)
    [AlgebraicGeometry.IsOpenImmersion ((schemeLFTOfOverComplex Y hLFT).restrictι V).hom.left]
    {n k : ℕ} (g' : Fin k → MvPolynomial (ULift.{0} (Fin n)) ℂ)
    (q : complexPointLocallyRingedSpace Y m ⟶
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace)
    (hqC : ComplexAnalytic.IsCLinearHom q
      (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y))
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).algebraMap)
    (isoAn : ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V) ≅
      ComplexAnalytic.AnalyticSpace.analytification g')
    (zC : ComplexPoint Y) (hyV' : zC.underlying ∈ V)
    (x : ComplexPoint Y → ULift.{0} (Fin n) → ℂ)
    (wUOf : ∀ (w : ComplexPoint Y), w.underlying ∈ V →
      ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V))
    (hwUOf : ∀ (w : ComplexPoint Y) (hw : w.underlying ∈ V),
      (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base (wUOf w hw) =
        q.base w)
    (wUz : ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V))
    (hwUz : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz =
      q.base zC)
    (yGOf : ∀ (w : ComplexPoint Y), w.underlying ∈ V →
      ComplexAnalytic.AnalyticSpace.analytification g')
    (hy_eq : ∀ (w : ComplexPoint Y) (hw : w.underlying ∈ V),
      isoAn.hom.toLRSHom.base (wUOf w hw) = yGOf w hw)
    (hbasePtGen : ∀ (w : ComplexPoint Y) (hw : w.underlying ∈ V),
      ComplexAnalytic.basePt g' (yGOf w hw) = x w)
    {U₀ : TopologicalSpace.Opens (ULift.{0} (Fin n) → ℂ)}
    (hWopen : IsOpen {w : ComplexPoint Y | w.underlying ∈ V ∧ x w ∈ U₀})
    (f : OkaRing U₀)
    (s1 : (ComplexAnalytic.AnalyticSpace.analytification g').presheaf.obj
      (op ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀)))
    (hs1def : s1 = ((ComplexAnalytic.analytificationIncl g').c.app (op U₀)).hom f)
    (s2 : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj
      (op ((Opens.map isoAn.hom.toLRSHom.base).obj
        ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀))))
    (hs2def : s2 = ((isoAn.hom.toLRSHom.c.app
      (op ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀))).hom s1))
    {W3 : TopologicalSpace.Opens (TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)))}
    (s3 : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj (op W3))
    (qsec : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj
      (op ((Opens.map q.base).obj W3)))
    (hqsecdef : qsec = ((q.c.app (op W3)).hom s3))
    (hs3val : ∀ᶠ u in 𝓝 wUz,
      ∀ (hu : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base u ∈ W3)
        (hu2 : u ∈ (Opens.map isoAn.hom.toLRSHom.base).obj
          ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀)),
        ComplexAnalytic.AnalyticSpace.eval _ _ hu s3 =
          ComplexAnalytic.AnalyticSpace.eval _ _ hu2 s2) :
    ∀ᶠ w in 𝓝 zC, ∀ (h1 : w ∈ (Opens.map q.base).obj W3)
        (h2 : w ∈ (⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
          Opens (TopCat.of (ComplexPoint Y)))),
      qsec ⟨w, h1⟩ =
        (fun w : ↥(⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
            Opens (TopCat.of (ComplexPoint Y))) =>
          OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f) ⟨w, h2⟩ := by
  classical
  have htendU : Filter.Tendsto
      (fun w => if h : w.underlying ∈ V then wUOf w h else wUz)
      (𝓝 zC) (𝓝 wUz) := by
    have hFemb : Topology.IsOpenEmbedding
        (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base :=
      ComplexAnalytic.isOpenEmbedding_analytification_map_restrictι
        (schemeLFTOfOverComplex Y hLFT) V
    have hQtend : Filter.Tendsto (fun w => q.base w) (𝓝 zC) (𝓝 (q.base zC)) :=
      q.base.hom.continuous.tendsto zC
    have htendComp : Filter.Tendsto
        ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base ∘
          (fun w => if h : w.underlying ∈ V then wUOf w h else wUz))
        (𝓝 zC)
        (𝓝 ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz)) := by
      have hEq : ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base ∘
            (fun w => if h : w.underlying ∈ V then wUOf w h else wUz)) =ᶠ[𝓝 zC]
          (fun w => q.base w) := by
        filter_upwards [(Point.isOpen_overOpen V).mem_nhds hyV'] with w hwVover
        have hwV' : w.underlying ∈ V := hwVover
        show (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base
            (if h : w.underlying ∈ V then wUOf w h else wUz) = q.base w
        rw [dif_pos hwV']
        exact hwUOf w hwV'
      rw [hwUz]
      exact Filter.Tendsto.congr' hEq.symm hQtend
    exact hFemb.tendsto_nhds_iff.mpr htendComp
  have hcastW3 : ∀ {t1 t2 : TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT))}
      (h : t1 = t2) (ht1 : t1 ∈ W3) (ht2 : t2 ∈ W3)
      (s : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj
        (op W3)),
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).eval t1 ht1 s =
        (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).eval t2 ht2 s := by
    intro t1 t2 h ht1 ht2 s
    subst h
    rfl
  have hcastU : ∀ {t1 t2 : TopCat.of (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V))}
      (h : t1 = t2) (ht1 : t1 ∈ (Opens.map isoAn.hom.toLRSHom.base).obj ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀)) (ht2 : t2 ∈ (Opens.map isoAn.hom.toLRSHom.base).obj ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀))
      (s : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj
        (op ((Opens.map isoAn.hom.toLRSHom.base).obj ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀)))),
      (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).eval t1 ht1 s =
        (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).eval t2 ht2 s := by
    intro t1 t2 h ht1 ht2 s
    subst h
    rfl
  have hcastOka : ∀ {t1 t2 : ULift.{0} (Fin n) → ℂ} (h : t1 = t2)
      (ht1 : t1 ∈ U₀) (ht2 : t2 ∈ U₀) (g : OkaRing U₀),
      OkaRing.evalHom ht1 g = OkaRing.evalHom ht2 g := by
    intro t1 t2 h ht1 ht2 g
    subst h
    rfl
  have hval : ∀ᶠ w in 𝓝 zC, ∀ (h1 : w ∈ (Opens.map q.base).obj W3)
      (h2 : w ∈ (⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
        Opens (TopCat.of (ComplexPoint Y)))),
      qsec ⟨w, h1⟩ =
        (fun w : ↥(⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
            Opens (TopCat.of (ComplexPoint Y))) =>
          OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f) ⟨w, h2⟩ := by
    filter_upwards [htendU.eventually hs3val,
      (Point.isOpen_overOpen V).mem_nhds hyV'] with w hw_event hwVover h1 h2
    have hwV' : w.underlying ∈ V := hwVover
    have hjunk : (if h : w.underlying ∈ V then wUOf w h else wUz) = wUOf w hwV' :=
      dif_pos hwV'
    have h1' : q.base w ∈ W3 := h1
    have hpt : (ComplexAnalytic.analytificationIncl g').base (yGOf w hwV') = x w :=
      (show (ComplexAnalytic.analytificationIncl g').base (yGOf w hwV') =
        ComplexAnalytic.basePt g' (yGOf w hwV') from rfl).trans (hbasePtGen w hwV')
    have hxU : (ComplexAnalytic.analytificationIncl g').base
        (isoAn.hom.toLRSHom.base (wUOf w hwV')) ∈ U₀ := by
      rw [hy_eq w hwV', hpt]
      exact h2.2
    have hyW1 : isoAn.hom.toLRSHom.base (wUOf w hwV') ∈ (Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀ := hxU
    have hu2 : wUOf w hwV' ∈ (Opens.map isoAn.hom.toLRSHom.base).obj ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀) := hxU
    have hu : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base
        (wUOf w hwV') ∈ W3 := by
      rw [hwUOf w hwV']
      exact h1'
    have hu_j : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base
        (if h : w.underlying ∈ V then wUOf w h else wUz) ∈ W3 := by
      rw [hjunk]
      exact hu
    have hu2_j : (if h : w.underlying ∈ V then wUOf w h else wUz) ∈ (Opens.map isoAn.hom.toLRSHom.base).obj ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀) := by
      rw [hjunk]
      exact hu2
    have hs3j := hw_event hu_j hu2_j
    have hv2a : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).eval (wUOf w hwV') hu2 s2 =
        (ComplexAnalytic.AnalyticSpace.analytification g').eval
          (isoAn.hom.toLRSHom.base (wUOf w hwV')) hyW1 s1 := by
      rw [hs2def]
      exact ComplexAnalytic.AnalyticSpace.eval_c_app isoAn.hom.toLRSHom
        isoAn.hom.isCLinear (wUOf w hwV') hyW1 s1
    have hv2b : (ComplexAnalytic.AnalyticSpace.analytification g').eval
          (isoAn.hom.toLRSHom.base (wUOf w hwV')) hyW1 s1 =
        (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).eval
          ((ComplexAnalytic.analytificationIncl g').base
            (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f := by
      have hRHS : (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).eval
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f =
          (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).evalStalk
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV')))
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) :=
        ComplexAnalytic.AnalyticSpace.eval_apply _ _ _ _
      rw [hs1def, ComplexAnalytic.AnalyticSpace.eval_apply, hRHS]
      have hgerm1 : (ComplexAnalytic.AnalyticSpace.analytification g').presheaf.germ
            ((Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀)
            (isoAn.hom.toLRSHom.base (wUOf w hwV')) hyW1
            (((ComplexAnalytic.analytificationIncl g').c.app (op U₀)).hom f) =
          ((ComplexAnalytic.analytificationIncl g').stalkMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) :=
        (LocallyRingedSpace.stalkMap_germ_apply
          (ComplexAnalytic.analytificationIncl g') U₀
          (isoAn.hom.toLRSHom.base (wUOf w hwV')) hxU f).symm
      rw [hgerm1]
      have hlinIncl : ComplexAnalytic.IsCLinearHom (ComplexAnalytic.analytificationIncl g')
          (ComplexAnalytic.AnalyticSpace.analytification g').algebraMap
          (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).algebraMap :=
        (ComplexAnalytic.isCLinearHom_zeroLocusSubspaceι_polySection g').comp
          (ComplexAnalytic.isCLinearHom_ofRestrict_complexSpace _)
      have hconst1 : ((ComplexAnalytic.analytificationIncl g').stalkMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).stalkAlgMap
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) (OkaRing.evalHom hxU f)) =
          (ComplexAnalytic.AnalyticSpace.analytification g').stalkAlgMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV')) (OkaRing.evalHom hxU f) :=
        hlinIncl.stalkAlgMap _ _
      have hc : (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).evalStalk
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV')))
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) =
          OkaRing.evalHom hxU f :=
        (ComplexAnalytic.AnalyticSpace.eval_apply _ _ _ _).symm.trans
          (ComplexAnalytic.AnalyticSpace.eval_complexAffineSpace_apply _ _ _)
      rw [hc]
      refine ((ComplexAnalytic.AnalyticSpace.analytification g').evalStalk_eq_iff _ _).2 ?_
      haveI : IsLocalRing ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.stalk
          ((ComplexAnalytic.analytificationIncl g').base
            (isoAn.hom.toLRSHom.base (wUOf w hwV')))) :=
        (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).toLocallyRingedSpace.isLocalRing _
      have hmem : ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) -
          (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).stalkAlgMap
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV'))) (OkaRing.evalHom hxU f) ∈
          IsLocalRing.maximalIdeal
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.stalk
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV')))) := by
        have h := (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).sub_stalkAlgMap_evalStalk_mem
          ((ComplexAnalytic.analytificationIncl g').base
            (isoAn.hom.toLRSHom.base (wUOf w hwV')))
          ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f)
        rwa [hc] at h
      haveI : IsLocalHom ((ComplexAnalytic.analytificationIncl g').stalkMap
          (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom :=
        (ComplexAnalytic.analytificationIncl g').prop _
      have h2 := _root_.map_nonunit
        ((ComplexAnalytic.analytificationIncl g').stalkMap
          (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom _ hmem
      have heq : ((ComplexAnalytic.analytificationIncl g').stalkMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom
            (((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) -
            (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).stalkAlgMap
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) (OkaRing.evalHom hxU f)) =
          ((ComplexAnalytic.analytificationIncl g').stalkMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) -
          (ComplexAnalytic.AnalyticSpace.analytification g').stalkAlgMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV')) (OkaRing.evalHom hxU f) :=
        (map_sub _ _ _).trans (congrArg (fun t =>
          ((ComplexAnalytic.analytificationIncl g').stalkMap
            (isoAn.hom.toLRSHom.base (wUOf w hwV'))).hom
            ((ComplexAnalytic.AnalyticSpace.complexAffineSpace n).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base
                (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f) - t) hconst1)
      exact heq ▸ h2
    set aW := (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ
      W3 (q.base w) h1' s3 with haWdef
    have hqgerm : (complexPointLocallyRingedSpace Y m).presheaf.germ
        ((Opens.map q.base).obj W3) w h1 qsec = (q.stalkMap w).hom aW := by
      rw [hqsecdef, haWdef]
      exact (LocallyRingedSpace.stalkMap_germ_apply q W3 w h1' s3).symm
    have hqsecval : qsec ⟨w, h1⟩ =
        Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w ((q.stalkMap w).hom aW) := by
      have h1eval : Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w
            ((complexPointLocallyRingedSpace Y m).presheaf.germ
              ((Opens.map q.base).obj W3) w h1 qsec) = qsec ⟨w, h1⟩ :=
        (Manifold.eval_germ'
          (show TopologicalSpace.Opens (ComplexPoint Y) from (Opens.map q.base).obj W3)
          h1 qsec).trans
          (Manifold.extendSection_of_mem ℂ (Fin m → ℂ) qsec h1)
      exact h1eval.symm.trans (congrArg
        (Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w) hqgerm)
    have hqeval : Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w
          ((q.stalkMap w).hom aW) =
        (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).evalStalk (q.base w) aW := by
      haveI : IsLocalHom (q.stalkMap w).hom := q.prop w
      set c := (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).evalStalk (q.base w) aW with hcdef
      have hmemT : aW - (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).stalkAlgMap
            (q.base w) c ∈ IsLocalRing.maximalIdeal
            ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).presheaf.stalk (q.base w)) :=
        (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).sub_stalkAlgMap_evalStalk_mem
          (q.base w) aW
      have hconst : (q.stalkMap w).hom
            ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).stalkAlgMap (q.base w) c) =
          (complexPointLocallyRingedSpace Y m).stalkAlgMap
            (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)) w c :=
        hqC.stalkAlgMap w c
      have hmemD : (q.stalkMap w).hom aW - (complexPointLocallyRingedSpace Y m).stalkAlgMap
            (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)) w c ∈
          IsLocalRing.maximalIdeal ((complexPointLocallyRingedSpace Y m).presheaf.stalk w) := by
        have h := _root_.map_nonunit (q.stalkMap w).hom _ hmemT
        rwa [map_sub, hconst] at h
      have hconstM : (complexPointLocallyRingedSpace Y m).stalkAlgMap
            (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)) w c =
          Manifold.const ℂ (Fin m → ℂ) (ComplexPoint Y) w c :=
        (AlgebraicGeometry.LocallyRingedSpace.stalkAlgMap_apply _ _ _ _).trans
          (Manifold.const_apply (M := ComplexPoint Y) ℂ (Fin m → ℂ) w c).symm
      have hev0 : Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w
            ((q.stalkMap w).hom aW -
              (complexPointLocallyRingedSpace Y m).stalkAlgMap
                (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)) w c) = 0 :=
        (Manifold.mem_maximalIdeal_iff_eval (Fin m → ℂ) _).mp hmemD
      have hevconst : Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w
            ((complexPointLocallyRingedSpace Y m).stalkAlgMap
              (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)) w c) = c := by
        rw [hconstM]
        exact Manifold.eval_const (Fin m → ℂ) c
      have hev0' : Manifold.eval ℂ (Fin m → ℂ) (ComplexPoint Y) w
            ((q.stalkMap w).hom aW) - c = 0 := by
        rw [← hevconst]
        exact (map_sub _ _ _).symm.trans hev0
      exact sub_eq_zero.mp hev0'
    calc qsec ⟨w, h1⟩
        = (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).eval (q.base w) h1' s3 := by
          rw [hqsecval, hqeval]
          exact (ComplexAnalytic.AnalyticSpace.eval_apply
            (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)) (q.base w) h1' s3).symm
      _ = (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).eval
            ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base
              (if h : w.underlying ∈ V then wUOf w h else wUz)) hu_j s3 :=
          (hcastW3 ((congrArg
            (fun u => (ComplexAnalytic.analytification.map
              ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base u) hjunk).trans
            (hwUOf w hwV')) hu_j h1' s3).symm
      _ = (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).eval
            (if h : w.underlying ∈ V then wUOf w h else wUz) hu2_j s2 := hs3j
      _ = (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).eval (wUOf w hwV') hu2 s2 :=
          hcastU hjunk hu2_j hu2 s2
      _ = (ComplexAnalytic.AnalyticSpace.analytification g').eval
            (isoAn.hom.toLRSHom.base (wUOf w hwV')) hyW1 s1 := hv2a
      _ = (ComplexAnalytic.AnalyticSpace.complexAffineSpace n).eval
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f := hv2b
      _ = OkaRing.evalHom hxU f :=
          ComplexAnalytic.AnalyticSpace.eval_complexAffineSpace_apply
            ((ComplexAnalytic.analytificationIncl g').base
              (isoAn.hom.toLRSHom.base (wUOf w hwV'))) hxU f
      _ = OkaRing.evalHom (show x w ∈ U₀ from h2.2) f :=
          hcastOka ((congrArg
            (fun t => (ComplexAnalytic.analytificationIncl g').base t)
            (hy_eq w hwV')).trans hpt) hxU h2.2 f
  exact hval

private theorem comparisonStalkHTAux
    {Y : Over (Spec (CommRingCat.of ℂ))} {m : ℕ} [SmoothOfRelativeDimension m Y.hom]
    {n k : ℕ} (zC : ComplexPoint Y) (V : Y.left.Opens) (hVaff : IsAffineOpen V) (hyV0 : zC.underlying ∈ V)
    (P : Algebra.SubmersivePresentation ℂ Γ(Y.left, V) (ULift.{0} (Fin n)) (Fin k))
    (a : ULift.{0} (Fin n) → ℂ)
    (hdet : (Matrix.of fun i j =>
        MvPolynomial.eval a (MvPolynomial.pderiv (P.map i) (P.relation j))).det ≠ 0)
    (hinj : Function.Injective P.map)
    (x : ComplexPoint Y → ULift.{0} (Fin n) → ℂ)
    (hxdef : ∀ (w' : ComplexPoint Y) (i : ULift.{0} (Fin n)), x w' i = Point.evaluate V (P.val i) w') (hx_z : x zC = a)
    (hevGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V) (s : Γ(Y.left, V)),
      Point.evaluate V s w' = ((Y.left.presheaf.germ V w'.underlying hw') ≫ w'.stalkHom).hom s)
    (hevalGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V)
      (p : MvPolynomial (ULift.{0} (Fin n)) ℂ),
      Point.evaluate V (MvPolynomial.aeval P.val p) w' = MvPolynomial.eval (x w') p)
    (η : ULift.{0} (Fin m) ≃ {i : ULift.{0} (Fin n) // i ∉ Set.range P.map})
    (ξu : ComplexPoint Y → ULift.{0} (Fin m) → ℂ)
    (hξudef : ξu = fun w' => (fun t l => t (η l)) (x w'))
    (b : ULift.{0} (Fin m) → ℂ) (hbdef : b = ξu zC) :
    ∃ Θ : OpenPartialHomeomorph (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ),
      Θ ((fun w i => (ComplexPoint.localChart Y m zC) w i.down) zC) = b ∧
      AnalyticAt ℂ (Θ : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ))
        ((fun w i => (ComplexPoint.localChart Y m zC) w i.down) zC) ∧
      AnalyticAt ℂ (Θ.symm : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ))
        (Θ ((fun w i => (ComplexPoint.localChart Y m zC) w i.down) zC)) ∧
      (∀ᶠ w in 𝓝 zC, Θ ((fun w i => (ComplexPoint.localChart Y m zC) w i.down) w) = ξu w) ∧
      (∀ᶠ w in 𝓝 zC, Θ.symm (ξu w) = (fun w i => (ComplexPoint.localChart Y m zC) w i.down) w) ∧
      (fun w i => (ComplexPoint.localChart Y m zC) w i.down) zC ∈ Θ.source ∧ b ∈ Θ.target := by
  let χ := ComplexPoint.localChart Y m zC
  let χu : ComplexPoint Y → ULift.{0} (Fin m) → ℂ := fun w i => χ w i.down
  let y : Y.left := zC.underlying
  have hyV' : y ∈ V := hyV0
  have hzCsrc : zC ∈ χ.source := ComplexPoint.mem_localChart_source Y m zC
  haveI : IsAffine V.toScheme := hVaff
  set ξ' : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin m) → ℂ) :=
    fun t l => t (η l) with hξ'def
  have hT : ∃ Θ : OpenPartialHomeomorph (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ),
      Θ (χu zC) = b ∧
      AnalyticAt ℂ (Θ : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ)) (χu zC) ∧
      AnalyticAt ℂ (Θ.symm : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ))
        (Θ (χu zC)) ∧
      (∀ᶠ w in 𝓝 zC, Θ (χu w) = ξu w) ∧ (∀ᶠ w in 𝓝 zC, Θ.symm (ξu w) = χu w) ∧
      χu zC ∈ Θ.source ∧ b ∈ Θ.target := by
    -- The evaluation-coordinate map in the chart `χ`, its derivative, and relations.
    set Φ : (Fin m → ℂ) → (ULift.{0} (Fin n) → ℂ) := fun u => x (χ.symm u) with hΦdef
    have hΦan : AnalyticAt ℂ Φ (χ zC) := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine AnalyticAt.congr
        (ComplexPoint.analyticAt_localChart_symm_evaluate (X := Y) (d := m) zC
          (χ.map_source hzCsrc) V (P.val i)
          (by rw [χ.left_inv hzCsrc]; exact hyV')) ?_
      filter_upwards with u
      exact (hxdef (χ.symm u) i).symm
    have hΦval : Φ (χ zC) = a := by
      show x (χ.symm (χ zC)) = a
      rw [χ.left_inv hzCsrc, hx_z]
    set Dapp : ULift.{0} (Fin n) → (Fin m → ℂ) → ℂ :=
      fun i v => fderiv ℂ Φ (χ zC) v i with hDappdef
    have hrelD : ∀ (j : Fin k) (v : Fin m → ℂ),
        ∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i (P.relation j)) * Dapp i v = 0 := by
      intro j v
      have hΦderiv : HasFDerivAt Φ (fderiv ℂ Φ (χ zC)) (χ zC) :=
        hΦan.differentiableAt.hasFDerivAt
      have hH1 : HasFDerivAt (fun u => MvPolynomial.eval (Φ u) (P.relation j))
          (((∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i (P.relation j)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ) i).comp
            (fderiv ℂ Φ (χ zC)))) (χ zC) := by
        have hg : HasFDerivAt (fun t => MvPolynomial.eval t (P.relation j))
            (∑ i, MvPolynomial.eval (Φ (χ zC)) (MvPolynomial.pderiv i (P.relation j)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ) i)
            (Φ (χ zC)) :=
          MvPolynomial.hasFDerivAt_eval (P.relation j) (Φ (χ zC))
        have h2 := hg.comp (χ zC) hΦderiv
        rwa [hΦval] at h2
      have hHeq : (fun u => MvPolynomial.eval (Φ u) (P.relation j)) =ᶠ[𝓝 (χ zC)] 0 := by
        have h1 : ∀ᶠ u in 𝓝 (χ zC), χ.symm u ∈ Point.overOpen V := by
          have hc : ContinuousAt χ.symm (χ zC) := χ.continuousAt_symm (χ.map_source hzCsrc)
          have hmem : χ.symm (χ zC) ∈ Point.overOpen V := by
            rw [χ.left_inv hzCsrc]; exact hyV'
          exact hc.eventually ((Point.isOpen_overOpen V).mem_nhds hmem)
        filter_upwards [h1] with u hu
        show MvPolynomial.eval (x (χ.symm u)) (P.relation j) = 0
        rw [← hevalGen (χ.symm u) hu (P.relation j), P.aeval_val_relation j]
        simp [Point.evaluate, dif_pos hu]
      have hH0 : HasFDerivAt (fun u => MvPolynomial.eval (Φ u) (P.relation j)) 0 (χ zC) :=
        (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (χ zC)).congr_of_eventuallyEq hHeq
      have huniq := hH0.unique hH1
      have hv0 := congrArg (fun T : (Fin m → ℂ) →L[ℂ] ℂ => T v) huniq
      simpa [hDappdef] using hv0.symm
    have hdepD : ∀ (v : Fin m → ℂ), (∀ l, Dapp (η l) v = 0) → ∀ i, Dapp i v = 0 := by
      intro v hv i
      by_cases hi : i ∈ Set.range P.map
      · have hfree : ∀ l : ULift.{0} (Fin n), l ∉ Set.range P.map → Dapp l v = 0 := by
          intro l hl
          simpa using hv (η.symm ⟨l, hl⟩)
        have hvec : ∀ j₀ : Fin k, ∑ j : Fin k,
            MvPolynomial.eval a (MvPolynomial.pderiv (P.map j) (P.relation j₀)) *
              Dapp (P.map j) v = 0 := by
          intro j₀
          have h2 : (∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i (P.relation j₀)) *
                Dapp i v)
              = Finset.sum (Finset.univ.image P.map)
                (fun i => MvPolynomial.eval a (MvPolynomial.pderiv i (P.relation j₀)) * Dapp i v) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hi
            have h1 : MvPolynomial.eval a (MvPolynomial.pderiv i (P.relation j₀)) *
                Dapp i v = 0 := by
              rw [hfree i (fun hi2 => hi (by
                obtain ⟨j, rfl⟩ := hi2
                exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)), mul_zero]
            exact h1
          have h3 : Finset.sum (Finset.univ.image P.map)
                (fun i => MvPolynomial.eval a (MvPolynomial.pderiv i (P.relation j₀)) * Dapp i v)
              = ∑ j : Fin k,
                MvPolynomial.eval a (MvPolynomial.pderiv (P.map j) (P.relation j₀)) *
                  Dapp (P.map j) v :=
            Finset.sum_image (fun x _ y _ hxy => hinj hxy)
          exact h3.symm.trans (h2.symm.trans (hrelD j₀ v))
        have hvec0 : Matrix.vecMul (fun j => Dapp (P.map j) v) (Matrix.of fun i j =>
            MvPolynomial.eval a (MvPolynomial.pderiv (P.map i) (P.relation j))) = 0 := by
          funext j₀
          simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
          exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (hvec j₀)
        obtain ⟨j, rfl⟩ := hi
        have hd0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec0
        exact congrFun hd0 j
      · simpa using hv (η.symm ⟨i, hi⟩)
    -- Chart coordinates as evaluations of regular sections, represented through generators.
    set W0 : Y.left.Opens :=
      (ComplexPoint.localEtaleCoordinates Y m zC).ambientCoordinateOpen with hW0def
    set scoord : Fin m → Γ(Y.left, W0) :=
      fun l => (ComplexPoint.localEtaleCoordinates Y m zC).ambientCoordinateSection l with hsdef
    have hΓgermY : ∀ s : Γ(Y.left, V),
        (V.stalkIso ⟨y, hyV'⟩).hom (V.toScheme.presheaf.Γgerm ⟨y, hyV'⟩ (V.topIso.inv s)) =
          Y.left.presheaf.germ V y hyV' s := by
      intro s
      have he : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
        intro t _
        exact t.property
      have happ : V.ι.appLE V ⊤ he = V.topIso.inv := by
        rw [Scheme.Opens.ι_appLE]
        simp only [Scheme.Opens.topIso]
        congr 1
      have hsm : (V.ι.stalkMap ⟨y, hyV'⟩).hom (Y.left.presheaf.germ V y hyV' s) =
          V.toScheme.presheaf.germ ⊤ ⟨y, hyV'⟩ trivial (V.topIso.inv s) := by
        have h0 := Scheme.Hom.germ_stalkMap_apply (f := V.ι) V ⟨y, hyV'⟩ hyV' s
        refine h0.trans ?_
        have hres' := (TopCat.Presheaf.germ_res_apply V.toScheme.presheaf
            (homOfLE he) ⟨y, hyV'⟩ trivial (V.ι.app V s)).symm
        refine hres'.trans ?_
        have happLE : (V.toScheme.presheaf.map (homOfLE he).op).hom (V.ι.app V s) =
            V.topIso.inv.hom s := by
          change (V.ι.appLE V ⊤ he).hom s = V.topIso.inv.hom s
          rw [happ]
        exact congrArg (fun t => V.toScheme.presheaf.germ ⊤ ⟨y, hyV'⟩ trivial t) happLE
      have hinv : (V.stalkIso ⟨y, hyV'⟩).inv.hom (Y.left.presheaf.germ V y hyV' s) =
          V.toScheme.presheaf.Γgerm ⟨y, hyV'⟩ (V.topIso.inv s) := by
        rw [Scheme.Opens.stalkIso_inv]
        exact hsm
      rw [← hinv]
      exact ConcreteCategory.congr_hom
        (CategoryTheory.Iso.inv_hom_id (V.stalkIso ⟨y, hyV'⟩)) _
    have hmapcomp : ∀ {A B C : Y.left.Opens} (h1 : A ≤ B) (h2 : B ≤ C)
        (s : Y.left.presheaf.obj (op C)),
        Y.left.presheaf.map (homOfLE (le_trans h1 h2)).op s =
          Y.left.presheaf.map (homOfLE h1).op (Y.left.presheaf.map (homOfLE h2).op s) := by
      intro A B C h1 h2 s
      have e : (homOfLE (le_trans h1 h2)).op =
          (homOfLE h2).op ≫ (homOfLE h1).op := Subsingleton.elim _ _
      rw [e, Functor.map_comp]
      rfl
    have hgermrep : ∀ l : Fin m, ∃ (Pl Pu : MvPolynomial (ULift.{0} (Fin n)) ℂ),
        MvPolynomial.eval a Pu ≠ 0 ∧ ∀ᶠ w in 𝓝 zC,
          Point.evaluate W0 (scoord l) w =
            MvPolynomial.eval (x w) Pl / MvPolynomial.eval (x w) Pu := by
      intro l
      set Dη := ComplexPoint.localEtaleCoordinates Y m zC with hDdef
      have hyW0 : y ∈ W0 := ⟨⟨y, Dη.mem⟩, trivial, rfl⟩
      set eY : Y.left.presheaf.stalk y :=
        Y.left.presheaf.germ W0 y hyW0 (scoord l) with heYdef
      set eV : V.toScheme.presheaf.stalk ⟨y, hyV'⟩ :=
        (V.stalkIso ⟨y, hyV'⟩).inv.hom eY with heVdef
      set pS : PrimeSpectrum.Top Γ(V.toScheme, ⊤) :=
        V.toScheme.isoSpec.hom.base ⟨y, hyV'⟩ with hpSdef
      haveI : CategoryTheory.IsIso V.toScheme.isoSpec.hom.toLRSHom :=
        inferInstanceAs (CategoryTheory.IsIso
          (Scheme.forgetToLocallyRingedSpace.map V.toScheme.isoSpec.hom))
      haveI : CategoryTheory.IsIso (V.toScheme.isoSpec.hom.toLRSHom.toShHom.hom) :=
        CategoryTheory.Functor.map_isIso
          (LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace)
          V.toScheme.isoSpec.hom.toLRSHom
      haveI : CategoryTheory.IsIso (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩) :=
        AlgebraicGeometry.PresheafedSpace.stalkMap.isIso
          (V.toScheme.isoSpec.hom.toLRSHom.toShHom.hom) ⟨y, hyV'⟩
      set eS : (structurePresheafInCommRingCat Γ(V.toScheme, ⊤)).stalk pS :=
        (CategoryTheory.asIso (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩)).inv.hom eV
        with heSdef
      have heSmap : (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom eS = eV := by
        show (CategoryTheory.asIso
            (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩)).hom.hom
            ((CategoryTheory.asIso
              (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩)).inv.hom eV) = eV
        rw [← ConcreteCategory.comp_apply]
        exact ConcreteCategory.congr_hom
          (CategoryTheory.Iso.inv_hom_id
            (CategoryTheory.asIso (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩))) eV
      have hhom_toStalk : ∀ s : Γ(V.toScheme, ⊤),
          (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom
              (StructureSheaf.toStalk _ pS s) =
            V.toScheme.presheaf.Γgerm ⟨y, hyV'⟩ s := by
        intro s
        have h1 : StructureSheaf.toStalk _ pS s =
            (Spec Γ(V.toScheme, ⊤)).presheaf.germ ⊤ pS trivial
              ((Scheme.ΓSpecIso Γ(V.toScheme, ⊤)).inv s) := rfl
        rw [h1]
        refine Eq.trans (LocallyRingedSpace.stalkMap_germ_apply
          (f := V.toScheme.isoSpec.hom.toLRSHom) (U := ⊤) (x := ⟨y, hyV'⟩)
          (hx := trivial) ((Scheme.ΓSpecIso Γ(V.toScheme, ⊤)).inv s)) ?_
        change V.toScheme.presheaf.germ ⊤ ⟨y, hyV'⟩ trivial
            (V.toScheme.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(V.toScheme, ⊤)).inv s)) = _
        have happTopInv : V.toScheme.isoSpec.hom.appTop
              ((Scheme.ΓSpecIso Γ(V.toScheme, ⊤)).inv s) = s := by
          have h1 : (Scheme.ΓSpecIso Γ(V.toScheme, ⊤)).inv s =
              V.toScheme.isoSpec.inv.appTop s := by
            rw [Scheme.isoSpec_inv_appTop]
          rw [h1, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
            CategoryTheory.Iso.hom_inv_id]
          rfl
        exact congrArg _ happTopInv
      obtain ⟨⟨r, u⟩, hru⟩ := IsLocalization.surj (pS.asIdeal.primeCompl) eS
      have hru' : eS * StructureSheaf.toStalk _ pS (u : Γ(V.toScheme, ⊤)) =
          StructureSheaf.toStalk _ pS r := by
        exact hru
      have hstalk : eV * V.toScheme.presheaf.Γgerm ⟨y, hyV'⟩ (u : Γ(V.toScheme, ⊤)) =
          V.toScheme.presheaf.Γgerm ⟨y, hyV'⟩ r := by
        have h2 := congrArg (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom hru'
        have hmul : (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom
              (eS * StructureSheaf.toStalk _ pS (u : Γ(V.toScheme, ⊤)))
            = (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom eS *
              (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom
                (StructureSheaf.toStalk _ pS (u : Γ(V.toScheme, ⊤))) :=
          map_mul _ _ _
        rw [hmul, heSmap] at h2
        exact (hhom_toStalk (u : Γ(V.toScheme, ⊤))) ▸ ((hhom_toStalk r) ▸ h2)
      set r' : Γ(Y.left, V) := V.topIso.hom r with hr'def
      set u' : Γ(Y.left, V) := V.topIso.hom (u : Γ(V.toScheme, ⊤)) with hu'def
      have hrw : ∀ s : Γ(V.toScheme, ⊤), V.topIso.inv (V.topIso.hom s) = s :=
        fun s => ConcreteCategory.congr_hom (CategoryTheory.Iso.hom_inv_id V.topIso) s
      have hEqY : Y.left.presheaf.germ W0 y hyW0 (scoord l) *
            Y.left.presheaf.germ V y hyV' u' =
          Y.left.presheaf.germ V y hyV' r' := by
        have h3 := congrArg (V.stalkIso ⟨y, hyV'⟩).hom.hom hstalk
        have heV2 : (V.stalkIso ⟨y, hyV'⟩).hom.hom eV = eY := by
          rw [heVdef]
          exact ConcreteCategory.congr_hom
            (CategoryTheory.Iso.inv_hom_id (V.stalkIso ⟨y, hyV'⟩)) eY
        rw [map_mul, heV2, ← hrw (u : Γ(V.toScheme, ⊤)), ← hrw r, hΓgermY u',
          hΓgermY r'] at h3
        exact h3
      obtain ⟨Pl, hPl⟩ : ∃ Pl, MvPolynomial.aeval P.val Pl = r' := by
        obtain ⟨q, hq⟩ := P.quotientEquiv.surjective r'
        obtain ⟨Pl, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Pl, by rw [← hq]; simp [P.algebraMap_eq]⟩
      obtain ⟨Pu, hPu⟩ : ∃ Pu, MvPolynomial.aeval P.val Pu = u' := by
        obtain ⟨q, hq⟩ := P.quotientEquiv.surjective u'
        obtain ⟨Pu, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Pu, by rw [← hq]; simp [P.algebraMap_eq]⟩
      have hunit_u : IsUnit (Y.left.presheaf.germ V y hyV' u') := by
        have hu_unit : IsUnit (StructureSheaf.toStalk _ pS (u : Γ(V.toScheme, ⊤))) := by
          rw [← StructureSheaf.stalkAlgebra_map]
          exact IsLocalization.map_units _ u
        have hΓunit : IsUnit (V.toScheme.presheaf.Γgerm ⟨y, hyV'⟩ (u : Γ(V.toScheme, ⊤))) :=
          (hhom_toStalk (u : Γ(V.toScheme, ⊤))) ▸
            hu_unit.map (V.toScheme.isoSpec.hom.toLRSHom.stalkMap ⟨y, hyV'⟩).hom
        have h := hΓunit.map (V.stalkIso ⟨y, hyV'⟩).hom.hom
        rw [← hrw (u : Γ(V.toScheme, ⊤)), hΓgermY u'] at h
        exact h
      have hPu_ne : MvPolynomial.eval a Pu ≠ 0 := by
        have hne : Point.evaluate V u' zC ≠ 0 := by
          rw [hevGen zC hyV']
          exact isUnit_iff_ne_zero.mp (hunit_u.map zC.stalkHom.hom)
        have hevPu : MvPolynomial.eval a Pu = Point.evaluate V u' zC := by
          rw [← hx_z, ← hevalGen zC hyV' Pu, hPu]
        rw [hevPu]
        exact hne
      refine ⟨Pl, Pu, hPu_ne, ?_⟩
      have hEqGerm : Y.left.presheaf.germ (W0 ⊓ V) y ⟨hyW0, hyV'⟩
            (Y.left.presheaf.map (homOfLE inf_le_left).op (scoord l) *
              Y.left.presheaf.map (homOfLE inf_le_right).op u') =
          Y.left.presheaf.germ (W0 ⊓ V) y ⟨hyW0, hyV'⟩
            (Y.left.presheaf.map (homOfLE inf_le_right).op r') := by
        calc (Y.left.presheaf.germ (W0 ⊓ V) y ⟨hyW0, hyV'⟩).hom
              (Y.left.presheaf.map (homOfLE inf_le_left).op (scoord l) *
                Y.left.presheaf.map (homOfLE inf_le_right).op u')
            = (Y.left.presheaf.germ (W0 ⊓ V) y ⟨hyW0, hyV'⟩).hom
                (Y.left.presheaf.map (homOfLE inf_le_left).op (scoord l)) *
              (Y.left.presheaf.germ (W0 ⊓ V) y ⟨hyW0, hyV'⟩).hom
                (Y.left.presheaf.map (homOfLE inf_le_right).op u') :=
              map_mul _ _ _
          _ = Y.left.presheaf.germ W0 y hyW0 (scoord l) *
              Y.left.presheaf.germ V y hyV' u' := by
              congr 1
              · exact (Y.left.presheaf.germ_res_apply (homOfLE inf_le_left) y
                  (show y ∈ W0 ⊓ V from And.intro hyW0 hyV') (scoord l))
              · exact (Y.left.presheaf.germ_res_apply (homOfLE inf_le_right) y
                  (show y ∈ W0 ⊓ V from And.intro hyW0 hyV') u')
          _ = Y.left.presheaf.germ V y hyV' r' := hEqY
          _ = Y.left.presheaf.germ (W0 ⊓ V) y ⟨hyW0, hyV'⟩
                (Y.left.presheaf.map (homOfLE inf_le_right).op r') :=
              ((Y.left.presheaf.germ_res_apply (homOfLE inf_le_right) y
                (show y ∈ W0 ⊓ V from And.intro hyW0 hyV') r')).symm
      obtain ⟨W', hyW', iW'1, iW'2, hresW'⟩ :=
        TopCat.Presheaf.germ_eq _ y (show y ∈ W0 ⊓ V from And.intro hyW0 hyV') (show y ∈ W0 ⊓ V from And.intro hyW0 hyV') _ _ hEqGerm
      rw [show iW'2 = iW'1 from Subsingleton.elim _ _] at hresW'
      have hmulW : Y.left.presheaf.map iW'1.op
            (Y.left.presheaf.map (homOfLE inf_le_left).op (scoord l) *
              Y.left.presheaf.map (homOfLE inf_le_right).op u') =
          Y.left.presheaf.map iW'1.op
              (Y.left.presheaf.map (homOfLE inf_le_left).op (scoord l)) *
            Y.left.presheaf.map iW'1.op
              (Y.left.presheaf.map (homOfLE inf_le_right).op u') :=
        map_mul _ _ _
      rw [hmulW] at hresW'
      have hEqW' : Y.left.presheaf.map (homOfLE (le_trans iW'1.le inf_le_left)).op (scoord l) *
            Y.left.presheaf.map (homOfLE (le_trans iW'1.le inf_le_right)).op u' =
          Y.left.presheaf.map (homOfLE (le_trans iW'1.le inf_le_right)).op r' := by
        rw [hmapcomp iW'1.le inf_le_left, hmapcomp iW'1.le inf_le_right,
          hmapcomp iW'1.le inf_le_right]
        exact hresW'
      have hevcont : ∀ (s : Γ(Y.left, V)) (w₀ : ComplexPoint Y) (hw₀ : w₀.underlying ∈ V),
          ContinuousAt (fun w => Point.evaluate V s w) w₀ := by
        intro s w₀ hw₀
        have hw₀src : w₀ ∈ (ComplexPoint.localChart Y m w₀).source :=
          ComplexPoint.mem_localChart_source Y m w₀
        have han := ComplexPoint.analyticAt_localChart_symm_evaluate (X := Y) (d := m) w₀
          (w := ComplexPoint.localChart Y m w₀ w₀)
          ((ComplexPoint.localChart Y m w₀).map_source hw₀src) V s
          (by rw [(ComplexPoint.localChart Y m w₀).left_inv hw₀src]; exact hw₀)
        have hχcont : ContinuousAt (ComplexPoint.localChart Y m w₀) w₀ :=
          (ComplexPoint.localChart Y m w₀).continuousAt hw₀src
        have hcomp : ContinuousAt
            (fun w => Point.evaluate V s ((ComplexPoint.localChart Y m w₀).symm
              (ComplexPoint.localChart Y m w₀ w))) w₀ :=
          han.continuousAt.comp hχcont
        refine hcomp.congr ?_
        filter_upwards [(ComplexPoint.localChart Y m w₀).open_source.mem_nhds hw₀src]
          with w hw
        rw [(ComplexPoint.localChart Y m w₀).left_inv hw]
      have hevalmul : ∀ (t1 t2 : Γ(Y.left, W')) (w' : ComplexPoint Y)
          (hw' : w'.underlying ∈ W'),
          Point.evaluate W' (t1 * t2) w' =
            Point.evaluate W' t1 w' * Point.evaluate W' t2 w' := by
        intro t1 t2 w' hw'
        have hmul1 : (Y.left.presheaf.germ W' w'.underlying hw').hom (t1 * t2) =
            (Y.left.presheaf.germ W' w'.underlying hw').hom t1 *
              (Y.left.presheaf.germ W' w'.underlying hw').hom t2 :=
          map_mul _ _ _
        have hmul2 : w'.stalkHom.hom
              ((Y.left.presheaf.germ W' w'.underlying hw').hom t1 *
                (Y.left.presheaf.germ W' w'.underlying hw').hom t2) =
            w'.stalkHom.hom ((Y.left.presheaf.germ W' w'.underlying hw').hom t1) *
              w'.stalkHom.hom ((Y.left.presheaf.germ W' w'.underlying hw').hom t2) :=
          map_mul _ _ _
        simp only [Point.evaluate, dif_pos hw']
        rw [hmul1, hmul2]
      have hPucont : ContinuousAt (fun w => MvPolynomial.eval (x w) Pu) zC := by
        have h1 : ContinuousAt (fun w => Point.evaluate V (MvPolynomial.aeval P.val Pu) w)
            zC := hevcont _ zC hyV'
        refine h1.congr ?_
        filter_upwards [(Point.isOpen_overOpen V).mem_nhds hyV'] with w hw
        exact hevalGen w hw Pu
      have hne_ev : ∀ᶠ w in 𝓝 zC, MvPolynomial.eval (x w) Pu ≠ 0 :=
        hPucont.eventually_ne (by rw [hx_z]; exact hPu_ne)
      have hmemW' : ∀ᶠ w in 𝓝 zC, w.underlying ∈ W' := by
        have h1 : Point.overOpen W' ∈ 𝓝 zC := (Point.isOpen_overOpen W').mem_nhds hyW'
        filter_upwards [h1] with w hw
        exact hw
      filter_upwards [hmemW', hne_ev] with w hwW' hwne
      have hwV' : w.underlying ∈ V := le_trans iW'1.le inf_le_right hwW'
      have h1 : Point.evaluate W0 (scoord l) w * MvPolynomial.eval (x w) Pu =
          MvPolynomial.eval (x w) Pl := by
        have step1 : Point.evaluate W0 (scoord l) w =
            Point.evaluate W' (Y.left.presheaf.map
              (homOfLE (le_trans iW'1.le inf_le_left)).op (scoord l)) w :=
          Point.evaluate_res (le_trans iW'1.le inf_le_left) (scoord l) w hwW'
        have step2 : Point.evaluate V u' w =
            Point.evaluate W' (Y.left.presheaf.map
              (homOfLE (le_trans iW'1.le inf_le_right)).op u') w :=
          Point.evaluate_res (le_trans iW'1.le inf_le_right) u' w hwW'
        have step3 : Point.evaluate V r' w =
            Point.evaluate W' (Y.left.presheaf.map
              (homOfLE (le_trans iW'1.le inf_le_right)).op r') w :=
          Point.evaluate_res (le_trans iW'1.le inf_le_right) r' w hwW'
        rw [step1, ← hevalGen w hwV' Pu, hPu, step2, ← hevalmul _ _ _ hwW', hEqW', ← step3, ← hPl,
          hevalGen w hwV' Pl]
      exact (eq_div_iff hwne).mpr h1
    have hscoord : ∀ v : Fin m → ℂ, (∀ i, Dapp i v = 0) → v = 0 := by
      intro v hv
      have hΦv : fderiv ℂ Φ (χ zC) v = 0 := by
        funext i
        exact hv i
      funext l
      obtain ⟨Pl, Pu, hPu, hev⟩ := hgermrep l
      have hGlΦ : AnalyticAt ℂ (fun t => MvPolynomial.eval t Pl /
          MvPolynomial.eval t Pu) (Φ (χ zC)) :=
        (MvPolynomial.analyticAt_eval Pl (Φ (χ zC))).div
          (MvPolynomial.analyticAt_eval Pu (Φ (χ zC)))
          (by rw [hΦval]; exact hPu)
      have hcompEq : (fun u => Point.evaluate W0 (scoord l) (χ.symm u)) =ᶠ[𝓝 (χ zC)]
          (fun u => (fun t => MvPolynomial.eval t Pl / MvPolynomial.eval t Pu) (Φ u)) := by
        have htend : Filter.Tendsto χ.symm (𝓝 (χ zC)) (𝓝 zC) := by
          have hc : ContinuousAt χ.symm (χ zC) := χ.continuousAt_symm (χ.map_source hzCsrc)
          have hc2 : Filter.Tendsto χ.symm (𝓝 (χ zC)) (𝓝 (χ.symm (χ zC))) := hc
          rwa [χ.left_inv hzCsrc] at hc2
        exact htend.eventually hev
      have hprojEq : (fun u => Point.evaluate W0 (scoord l) (χ.symm u)) =ᶠ[𝓝 (χ zC)]
          (fun u => u l) := by
        filter_upwards [χ.open_target.mem_nhds (χ.map_source hzCsrc)] with u hu
        rw [← ComplexPoint.localChart_apply_component_eq_evaluate Y m zC (χ.symm u)
          (χ.symm_mapsTo hu) l, χ.right_inv hu]
      have hderiv1 : fderiv ℂ (fun u => Point.evaluate W0 (scoord l) (χ.symm u)) (χ zC) v =
          v l := by
        have h1 : fderiv ℂ (fun u => Point.evaluate W0 (scoord l) (χ.symm u)) (χ zC) =
            fderiv ℂ (fun u => u l) (χ zC) := hprojEq.fderiv_eq
        rw [h1]
        have h2 : (fun u : Fin m → ℂ => u l) =
            ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) l) := rfl
        rw [h2, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) l).hasFDerivAt.fderiv]
        rfl
      have hderiv2 : fderiv ℂ (fun u => Point.evaluate W0 (scoord l) (χ.symm u)) (χ zC) v =
          0 := by
        have hcomp : fderiv ℂ
              (fun u => (fun t => MvPolynomial.eval t Pl / MvPolynomial.eval t Pu) (Φ u)) (χ zC)
            = (fderiv ℂ (fun t => MvPolynomial.eval t Pl / MvPolynomial.eval t Pu)
                (Φ (χ zC))).comp (fderiv ℂ Φ (χ zC)) :=
          fderiv_comp (χ zC) hGlΦ.differentiableAt hΦan.differentiableAt
        rw [hcompEq.fderiv_eq, hcomp]
        simp [hΦv]
      exact hderiv1.symm.trans hderiv2
    -- The transition map `T` and its local biholomorphism package via the IFT.
    set Tfun : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ) :=
      fun yv => ξ' (Φ (fun i => yv (ULift.up i))) with hTfundef
    have hre_an : AnalyticAt ℂ (fun yv : ULift.{0} (Fin m) → ℂ => fun i => yv (ULift.up i))
        (χu zC) :=
      analyticAt_pi_iff.mpr (fun i =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin m) => ℂ)
          (ULift.up i)).analyticAt _)
    have hTfun_an : AnalyticAt ℂ Tfun (χu zC) := by
      refine analyticAt_pi_iff.mpr fun l => ?_
      have hcomp : AnalyticAt ℂ (((fun u => Φ u ((η l).1)) ∘
          (fun yv : ULift.{0} (Fin m) → ℂ => fun i => yv (ULift.up i)))) (χu zC) :=
        AnalyticAt.comp (f := fun yv : ULift.{0} (Fin m) → ℂ => fun i => yv (ULift.up i))
          (g := fun u => Φ u ((η l).1)) (x := χu zC)
          (analyticAt_pi_iff.mp hΦan ((η l).1)) hre_an
      exact hcomp
    have hTderiv_inj : Function.Injective (fderiv ℂ Tfun (χu zC)) := by
      refine (injective_iff_map_eq_zero _).mpr fun yv hyv => ?_
      have hcomp : ∀ l, Dapp ((η l).1) (fun i => yv (ULift.up i)) = 0 := by
        intro l
        have h2 : fderiv ℂ (fun yv => Tfun yv l) (χu zC) yv =
            Dapp ((η l).1) (fun i => yv (ULift.up i)) := by
          have hΦderiv : HasFDerivAt Φ (fderiv ℂ Φ (χ zC)) (χ zC) :=
            hΦan.differentiableAt.hasFDerivAt
          have hDcomp : HasFDerivAt (fun u => Φ u (η l).1)
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ)
                ((η l).1)).comp (fderiv ℂ Φ (χ zC))) (χ zC) :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ)
              ((η l).1)).hasFDerivAt.comp (χ zC) hΦderiv
          have hreCLM : (fun yv : ULift.{0} (Fin m) → ℂ => fun i => yv (ULift.up i)) =
              ⇑(ContinuousLinearMap.pi fun i =>
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin m) => ℂ)
                  (ULift.up i)) := rfl
          have hchain : HasFDerivAt (fun yv => Tfun yv l)
              (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ)
                  ((η l).1)).comp (fderiv ℂ Φ (χ zC))).comp
                (ContinuousLinearMap.pi fun i =>
                  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin m) => ℂ)
                    (ULift.up i))) (χu zC) := by
            have hre_deriv : HasFDerivAt (fun yv : ULift.{0} (Fin m) → ℂ => fun i => yv (ULift.up i))
                (ContinuousLinearMap.pi fun i =>
                  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin m) => ℂ)
                    (ULift.up i)) (χu zC) :=
              hreCLM ▸ (ContinuousLinearMap.pi fun i =>
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin m) => ℂ)
                  (ULift.up i)).hasFDerivAt
            exact hDcomp.comp (χu zC) hre_deriv
          exact DFunLike.congr_fun hchain.fderiv yv
        calc Dapp ((η l).1) (fun i => yv (ULift.up i))
            = fderiv ℂ (fun yv => Tfun yv l) (χu zC) yv := h2.symm
          _ = (fderiv ℂ Tfun (χu zC) yv) l :=
              DFunLike.congr_fun
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin m) => ℂ)
                  l).hasFDerivAt.comp (χu zC) hTfun_an.differentiableAt.hasFDerivAt).fderiv yv
          _ = 0 := by rw [hyv]; rfl
      have hzero : (fun i => yv (ULift.up i)) = 0 := hscoord _ (hdepD _ hcomp)
      funext l
      obtain ⟨i⟩ := l
      exact congrFun hzero i
    let L : (ULift.{0} (Fin m) → ℂ) ≃L[ℂ] (ULift.{0} (Fin m) → ℂ) :=
      (LinearEquiv.ofInjectiveEndo
        (fderiv ℂ Tfun (χu zC) : (ULift.{0} (Fin m) → ℂ) →ₗ[ℂ] (ULift.{0} (Fin m) → ℂ))
        hTderiv_inj).toContinuousLinearEquiv
    have hLD : (L : (ULift.{0} (Fin m) → ℂ) →L[ℂ] (ULift.{0} (Fin m) → ℂ)) =
        fderiv ℂ Tfun (χu zC) :=
      ContinuousLinearMap.ext fun _ => rfl
    have hstrict : HasStrictFDerivAt Tfun
        (L : (ULift.{0} (Fin m) → ℂ) →L[ℂ] (ULift.{0} (Fin m) → ℂ)) (χu zC) := by
      rw [hLD]
      exact hTfun_an.hasStrictFDerivAt
    have hΘb' : (hstrict.toOpenPartialHomeomorph Tfun) (χu zC) = b := by
      rw [hstrict.toOpenPartialHomeomorph_coe]
      show ξ' (Φ (χ zC)) = b
      rw [hΦval, hbdef, hξudef, ← hx_z]
    have hΘχ : ∀ᶠ w in 𝓝 zC, (hstrict.toOpenPartialHomeomorph Tfun) (χu w) = ξu w := by
      have h1 : ∀ᶠ w in 𝓝 zC, w ∈ χ.source := χ.open_source.mem_nhds hzCsrc
      filter_upwards [h1] with w hw
      rw [hstrict.toOpenPartialHomeomorph_coe]
      show ξ' (x (χ.symm (χ w))) = ξu w
      rw [χ.left_inv hw, hξudef]
    refine ⟨hstrict.toOpenPartialHomeomorph Tfun, hΘb', ?_, ?_, hΘχ, ?_,
      hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩
    · rw [hstrict.toOpenPartialHomeomorph_coe]
      exact hTfun_an
    · rw [hstrict.toOpenPartialHomeomorph_coe]
      have h := hstrict.analyticAt_localInverse hTfun_an
      rwa [HasStrictFDerivAt.localInverse_def] at h
    · have hχucont : ContinuousAt χu zC :=
        continuousAt_pi.mpr (fun i =>
          ((continuous_apply i.down).continuousAt.comp (χ.continuousAt hzCsrc)))
      have hχusrc : ∀ᶠ w in 𝓝 zC,
          χu w ∈ (hstrict.toOpenPartialHomeomorph Tfun).source :=
        hχucont.eventually
          ((hstrict.toOpenPartialHomeomorph Tfun).open_source.mem_nhds
            hstrict.mem_toOpenPartialHomeomorph_source)
      filter_upwards [hΘχ, hχusrc] with w hw1 hw2
      calc (hstrict.toOpenPartialHomeomorph Tfun).symm (ξu w)
          = (hstrict.toOpenPartialHomeomorph Tfun).symm
              ((hstrict.toOpenPartialHomeomorph Tfun) (χu w)) := by rw [hw1]
        _ = χu w := (hstrict.toOpenPartialHomeomorph Tfun).left_inv hw2
    · exact hΘb' ▸ (hstrict.toOpenPartialHomeomorph Tfun).map_source
        hstrict.mem_toOpenPartialHomeomorph_source
  exact hT

private theorem comparisonStalkEpsilonAux
    {Y : Over (Spec (CommRingCat.of ℂ))} {m : ℕ} [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) (V : Y.left.Opens)
    [AlgebraicGeometry.IsOpenImmersion ((schemeLFTOfOverComplex Y hLFT).restrictι V).hom.left]
    {n k : ℕ} (P : Algebra.SubmersivePresentation ℂ Γ(Y.left, V) (ULift.{0} (Fin n)) (Fin k))
    (a : ULift.{0} (Fin n) → ℂ) (g' : Fin k → MvPolynomial (ULift.{0} (Fin n)) ℂ)
    (q : complexPointLocallyRingedSpace Y m ⟶
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace)
    (hqC : ComplexAnalytic.IsCLinearHom q
      (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y))
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).algebraMap)
    (isoAn : ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V) ≅
      ComplexAnalytic.AnalyticSpace.analytification g')
    (zC : ComplexPoint Y) (hyV' : zC.underlying ∈ V)
    (x : ComplexPoint Y → ULift.{0} (Fin n) → ℂ)
    (hxdef : ∀ (w' : ComplexPoint Y) (i : ULift.{0} (Fin n)), x w' i = Point.evaluate V (P.val i) w') (hx_z : x zC = a)
    (hxcontOn : ContinuousOn x (Point.overOpen V))
    (wUOf : ∀ (w' : ComplexPoint Y), w'.underlying ∈ V →
      ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V))
    (hwUOf : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V),
      (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base (wUOf w' hw') =
        q.base w')
    (yGOf : ∀ (w' : ComplexPoint Y), w'.underlying ∈ V →
      ComplexAnalytic.AnalyticSpace.analytification g')
    (hy_eq : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V),
      isoAn.hom.toLRSHom.base (wUOf w' hw') = yGOf w' hw')
    (hbasePtGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V),
      ComplexAnalytic.basePt g' (yGOf w' hw') = x w')
    (wUz : ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V))
    (hwUz : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz =
      q.base zC)
    (yG : ComplexAnalytic.AnalyticSpace.analytification g')
    (hinclbase : (ComplexAnalytic.analytificationIncl g').base yG =
      ComplexAnalytic.basePt g' yG)
    (hbpz : ComplexAnalytic.basePt g' yG = a)
    (E0 : ((complexSpace (ULift.{0} (Fin n))).presheaf.stalk a) ≃+*
      ((complexSpace (ULift.{0} (Fin n))).presheaf.stalk
        ((ComplexAnalytic.analytificationIncl g').base yG)))
    (hE0def : E0 = RingEquiv.cast
      (R := fun t => ↥((complexSpace (ULift.{0} (Fin n))).presheaf.stalk t))
      (hinclbase.trans hbpz).symm)
    (hyG : yG = isoAn.hom.toLRSHom.base wUz)
    (E1 : ((ComplexAnalytic.AnalyticSpace.analytification g').presheaf.stalk yG) ≃+*
      ((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.stalk wUz))
    (hE1apply : ∀ s, E1 s = (isoAn.hom.toLRSHom.stalkMap wUz).hom
      (RingEquiv.cast (R := fun t => ↥((ComplexAnalytic.AnalyticSpace.analytification g').presheaf.stalk t)) hyG s))
    (E2 : ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.stalk
        (q.base zC)) ≃+*
      ((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.stalk wUz))
    (hE2apply : ∀ s, E2 s = ((ComplexAnalytic.analytification.map
      ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.stalkMap wUz).hom
      (RingEquiv.cast (R := fun t => ↥((ComplexAnalytic.analytification.obj
        (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.stalk t)) hwUz.symm s))
    (ε' : ((complexSpace (ULift.{0} (Fin n))).presheaf.stalk a) →+*
      (complexPointLocallyRingedSpace Y m).presheaf.stalk zC)
    (hε'apply : ∀ s, ε' s = (q.stalkMap zC).hom
      (E2.symm (E1 (((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom (E0 s))))) :
    ∀ (U₀ : Opens (ULift.{0} (Fin n) → ℂ)) (haU₀ : a ∈ U₀) (f : OkaRing U₀),
      ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : zC ∈ W)
        (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
        (∀ w (hw : w ∈ W), ∃ hxU : x w ∈ U₀, g ⟨w, hw⟩ = OkaRing.evalHom hxU f) ∧
        ε' ((complexSpace (ULift.{0} (Fin n))).presheaf.germ U₀ a haU₀ f) =
          (complexPointLocallyRingedSpace Y m).presheaf.germ W zC hzW g := by
  classical
  have hOkaAn : ∀ {ι : Type} [Fintype ι] (U : Opens (ι → ℂ)) (f : OkaRing U) {x : ι → ℂ}
      (hx : x ∈ U),
      AnalyticAt ℂ (fun t => if h : t ∈ U then OkaRing.evalHom h f else 0) x := by
    intro ι _ U f x hx
    have h2 : AnalyticOn ℂ f.toGlobalFun U.carrier := f.2
    have h1 : AnalyticAt ℂ f.toGlobalFun x := h2.analyticAt (U.isOpen.mem_nhds hx)
    refine h1.congr ?_
    filter_upwards [U.isOpen.mem_nhds hx] with t ht
    calc (OkaRing.toGlobalFun U f) t = (OkaRing.toFun U f) ⟨t, ht⟩ :=
          Subtype.val_injective.extend_apply (OkaRing.toFun U f) 0 ⟨t, ht⟩
      _ = (if h : t ∈ U then OkaRing.evalHom h f else 0) := by
          split
          · rfl
          · contradiction
  -- The pullback along evaluation coordinates computes `ε'`.
  have hε'formula : ∀ (U₀ : Opens (ULift.{0} (Fin n) → ℂ)) (haU₀ : a ∈ U₀) (f : OkaRing U₀),
      ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : zC ∈ W)
        (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
        (∀ w (hw : w ∈ W), ∃ hxU : x w ∈ U₀, g ⟨w, hw⟩ = OkaRing.evalHom hxU f) ∧
        ε' ((complexSpace (ULift.{0} (Fin n))).presheaf.germ U₀ a haU₀ f) =
          (complexPointLocallyRingedSpace Y m).presheaf.germ W zC hzW g := by
    intro U₀ haU₀ f
    have hxan : ∀ (w₀ : ComplexPoint Y) (hw₀ : w₀.underlying ∈ V),
        AnalyticAt ℂ (fun v => x ((ComplexPoint.localChart Y m w₀).symm v))
          ((ComplexPoint.localChart Y m w₀) w₀) := by
      intro w₀ hw₀
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine AnalyticAt.congr
        (ComplexPoint.analyticAt_localChart_symm_evaluate (X := Y) (d := m) w₀
          ((ComplexPoint.localChart Y m w₀).map_source
            (ComplexPoint.mem_localChart_source Y m w₀)) V (P.val i)
          (by rw [(ComplexPoint.localChart Y m w₀).left_inv
            (ComplexPoint.mem_localChart_source Y m w₀)]; exact hw₀)) ?_
      filter_upwards with u
      exact (hxdef ((ComplexPoint.localChart Y m w₀).symm u) i).symm
    have hWopen : IsOpen {w : ComplexPoint Y | w.underlying ∈ V ∧ x w ∈ U₀} := by
      have heq : {w : ComplexPoint Y | w.underlying ∈ V ∧ x w ∈ U₀} =
          Point.overOpen V ∩ x ⁻¹' ↑U₀ := by
        ext w
        exact Iff.rfl
      rw [heq]
      exact hxcontOn.isOpen_inter_preimage (Point.isOpen_overOpen V) U₀.isOpen
    have hgcont : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
        (fun w : ↥(⟨{w : ComplexPoint Y | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
            Opens (TopCat.of (ComplexPoint Y))) =>
          OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f) := by
      intro w₀
      show ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
        (fun w : ↥(⟨{w : ComplexPoint Y | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
            Opens (TopCat.of (ComplexPoint Y))) =>
          OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f) w₀
      rw [TauCeti.contMDiffAt_omega_iff_analyticAt]
      have han : AnalyticAt ℂ (fun v => (fun t => if h : t ∈ U₀ then
            OkaRing.evalHom h f else 0)
            (x ((ComplexPoint.localChart Y m w₀.1).symm v)))
          ((ComplexPoint.localChart Y m w₀.1) w₀.1) :=
        AnalyticAt.comp
          (f := fun v => x ((ComplexPoint.localChart Y m w₀.1).symm v))
          (g := fun t => if h : t ∈ U₀ then OkaRing.evalHom h f else 0)
          (x := (ComplexPoint.localChart Y m w₀.1) w₀.1)
          (hOkaAn U₀ f (show x ((ComplexPoint.localChart Y m w₀.1).symm
            ((ComplexPoint.localChart Y m w₀.1) w₀.1)) ∈ U₀ from by
            rw [(ComplexPoint.localChart Y m w₀.1).left_inv
              (ComplexPoint.mem_localChart_source Y m w₀.1)]
            exact w₀.2.2))
          (hxan w₀.1 w₀.2.1)
      refine han.congr ?_
      have htarget : ∀ᶠ v in 𝓝 ((ComplexPoint.localChart Y m w₀.1) w₀.1),
          v ∈ (extChartAt 𝓘(ℂ, Fin m → ℂ) w₀).target :=
        (isOpen_extChartAt_target (I := 𝓘(ℂ, Fin m → ℂ)) w₀).mem_nhds
          (mem_extChartAt_target (I := 𝓘(ℂ, Fin m → ℂ)) w₀)
      filter_upwards [htarget,
        TopologicalSpace.Opens.chartAt_subtypeVal_symm_eventuallyEq _] with v hv hw
      show (if h : x ((ComplexPoint.localChart Y m w₀.1).symm v) ∈ U₀
          then OkaRing.evalHom h f else 0) =
        OkaRing.evalHom (show x ((extChartAt 𝓘(ℂ, Fin m → ℂ) w₀).symm v).1 ∈ U₀ from
          ((extChartAt 𝓘(ℂ, Fin m → ℂ) w₀).symm v).2.2) f
      split
      · congr
      · exact absurd ((congrArg (fun t => x t ∈ U₀) hw.symm).mp
          ((extChartAt 𝓘(ℂ, Fin m → ℂ) w₀).symm v).2.2) (by assumption)
    refine ⟨⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩,
      ⟨hyV', by rw [hx_z]; exact haU₀⟩,
      ⟨fun w => OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f, hgcont⟩, ?_, ?_⟩
    · intro w hw
      exact ⟨hw.2, rfl⟩
    · -- Transport of germs through `E0`, `incl`, `E1`, `E2.symm`, and `q`.
      have hE0germU : E0 ((complexSpace _).presheaf.germ U₀ a haU₀ f) =
          (complexSpace _).presheaf.germ U₀
            ((ComplexAnalytic.analytificationIncl g').base yG)
            (show (ComplexAnalytic.analytificationIncl g').base yG ∈ U₀ from (hinclbase.trans hbpz).symm ▸ haU₀) f := by
        rw [hE0def]
        have key : ∀ {t1 t2 : ULift.{0} (Fin n) → ℂ} (h : t1 = t2) (ht1 : t1 ∈ U₀)
            (ht2 : t2 ∈ U₀),
            RingEquiv.cast (R := fun t => ↥((complexSpace _).presheaf.stalk t)) h
                ((complexSpace _).presheaf.germ U₀ t1 ht1 f) =
              (complexSpace _).presheaf.germ U₀ t2 ht2 f := by
          intro t1 t2 h ht1 ht2
          subst h
          rfl
        exact key (hinclbase.trans hbpz).symm _ _
      set W1 : Opens (TopCat.of (ComplexAnalytic.AnalyticSpace.analytification g')) :=
        (Opens.map (ComplexAnalytic.analytificationIncl g').base).obj U₀ with hW1def
      set s1 : (ComplexAnalytic.AnalyticSpace.analytification g').presheaf.obj (op W1) :=
        ((ComplexAnalytic.analytificationIncl g').c.app (op U₀)).hom f with hs1def
      have step1 : ((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom
            ((complexSpace _).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base yG)
              (show (ComplexAnalytic.analytificationIncl g').base yG ∈ U₀ from (hinclbase.trans hbpz).symm ▸ haU₀) f) =
          (ComplexAnalytic.AnalyticSpace.analytification g').presheaf.germ W1 yG
            (show (ComplexAnalytic.analytificationIncl g').base yG ∈ U₀ from (hinclbase.trans hbpz).symm ▸ haU₀) s1 :=
        LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _
      set W2 : Opens (TopCat.of (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V))) :=
        (Opens.map isoAn.hom.toLRSHom.base).obj W1 with hW2def
      set s2 : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj
          (op W2) :=
        (isoAn.hom.toLRSHom.c.app (op W1)).hom s1 with hs2def
      have hw2proof : wUz ∈ W2 := by
        show (ComplexAnalytic.analytificationIncl g').base
            (isoAn.hom.toLRSHom.base wUz) ∈ U₀
        rw [← hyG]
        exact (hinclbase.trans hbpz).symm ▸ haU₀
      have hcastgerm1 : ∀ {t1 t2 : TopCat.of (ComplexAnalytic.AnalyticSpace.analytification g')}
          (h : t1 = t2) (ht1 : t1 ∈ W1) (ht2 : t2 ∈ W1)
          (s : (ComplexAnalytic.AnalyticSpace.analytification g').presheaf.obj (op W1)),
          RingEquiv.cast (R := fun t => ↥((ComplexAnalytic.AnalyticSpace.analytification g').presheaf.stalk t)) h
              ((ComplexAnalytic.AnalyticSpace.analytification g').presheaf.germ W1 t1 ht1 s) =
            (ComplexAnalytic.AnalyticSpace.analytification g').presheaf.germ W1 t2 ht2 s := by
        intro t1 t2 h ht1 ht2 s
        subst h
        rfl
      have step2 : E1 (((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom
            ((complexSpace _).presheaf.germ U₀
              ((ComplexAnalytic.analytificationIncl g').base yG)
              (show (ComplexAnalytic.analytificationIncl g').base yG ∈ U₀ from (hinclbase.trans hbpz).symm ▸ haU₀) f)) =
          (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ W2 wUz hw2proof s2 := by
        rw [hE1apply, step1]
        exact (congrArg (fun g => (isoAn.hom.toLRSHom.stalkMap wUz).hom g)
          (hcastgerm1 hyG _ hw2proof s1)).trans
          (LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _)
      have step3 : ∃ (W3 : Opens (TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT))))
          (hzW3 : q.base zC ∈ W3)
          (s3 : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj
            (op W3)),
          E2.symm ((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ
              W2 wUz hw2proof s2) =
            (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
              (q.base zC) hzW3 s3 ∧
          ∀ᶠ u in 𝓝 wUz,
            ∀ (hu : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base u ∈ W3)
              (hu2 : u ∈ W2),
              ComplexAnalytic.AnalyticSpace.eval _ _ hu s3 =
                ComplexAnalytic.AnalyticSpace.eval _ _ hu2 s2 := by
        have hemb0 : Topology.IsOpenEmbedding
            (Subtype.val : (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)) → TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT))) :=
          (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)).isOpen.isOpenEmbedding_subtypeVal
        have hfact : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom =
            (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom ≫
              ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom := by
          have h := congrArg ComplexAnalytic.AnalyticSpace.Hom.toLRSHom
            (ComplexAnalytic.analytificationOpenImmersionIso_hom_ofRestrict
              (f := (schemeLFTOfOverComplex Y hLFT).restrictι V))
          exact h.symm.trans (show (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom ≫
              (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)))).toLRSHom =
            (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom ≫
              ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                (ComplexAnalytic.analytificationOpenImmersionPreimage
                  ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom from rfl)
        have hbase : ∀ u, (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base u) = u := by
          intro u
          have h := ConcreteCategory.congr_hom (congrArg
            (fun φ : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace ⟶
              (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace => φ.base)
            (congrArg ComplexAnalytic.AnalyticSpace.Hom.toLRSHom
              (CategoryTheory.Iso.hom_inv_id (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V))))) u
          change (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base u) = u at h
          exact h
        have h1m : (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz =
            ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.base
              ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) :=
          ConcreteCategory.congr_hom (congrArg
            (fun φ : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace ⟶
              (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace => φ.base)
            hfact) wUz
        set W2' : Opens (TopCat.of ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)))) :=
          (Opens.map (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base).obj W2 with hW2'def
        set s2' : ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
            (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.obj (op W2') :=
          ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.c.app (op W2)).hom s2 with hs2'def
        set W3 : Opens (TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT))) :=
          ⟨Subtype.val '' W2'.carrier, hemb0.isOpenMap W2'.carrier W2'.isOpen⟩ with hW3def
        set s3 : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj
            (op W3) := s2' with hs3def
        have hW2eq : (Opens.map (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base).obj W2' = W2 := by
          ext w
          show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base w) ∈ W2 ↔ w ∈ W2
          rw [hbase w]
        have hW3eq : (Opens.map
            ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.base).obj W3 =
            W2' := by
          ext ⟨t, ht⟩
          constructor
          · intro h
            obtain ⟨u, hu, rfl⟩ := h
            exact hu
          · intro h
            exact ⟨⟨t, ht⟩, h, rfl⟩
        have hevalres : ∀ {Z : ComplexAnalytic.AnalyticSpace}
            {W1 W2 : Opens (TopCat.of Z)} (h : W1 ≤ W2) (x : Z) (hx : x ∈ W1)
            (s : Z.presheaf.obj (op W2)),
            Z.eval x hx ((Z.presheaf.map (homOfLE h).op).hom s) = Z.eval x (h hx) s := by
          intro Z W1 W2 h x hx s
          rw [ComplexAnalytic.AnalyticSpace.eval_apply,
            ComplexAnalytic.AnalyticSpace.eval_apply, Z.presheaf.germ_res_apply]
        have hcastgerm2 : ∀ {t1 t2 : TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT))}
              (h : t1 = t2) (ht1 : t1 ∈ W3) (ht2 : t2 ∈ W3)
              (s : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj
                (op W3)),
              RingEquiv.cast (R := fun t => ↥((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.stalk t)) h
                  ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ
                    W3 t1 ht1 s) =
                (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ
                  W3 t2 ht2 s := by
            intro t1 t2 h ht1 ht2 s
            subst h
            rfl
        have heqToHomcast : ∀ {V1 V2 : Opens (TopCat.of (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)))}
              (h : V1 = V2) (s : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj (op V1)),
              (eqToHom (congrArg (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj
                (congrArg op h))).hom s =
                cast (congrArg (fun W => ↥((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj (op W))) h) s := by
            intro V1 V2 h s
            subst h
            rfl
        have heqToHomcastT : ∀ {V1 V2 : Opens (TopCat.of (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)))}
              (h : V1 = V2) (s : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj (op V1)),
              (eqToHom (congrArg (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj
                (congrArg op h))).hom s =
                cast (congrArg (fun W => ↥((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.obj (op W))) h) s := by
            intro V1 V2 h s
            subst h
            rfl
        have hsec : ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.map
              (homOfLE hW3eq.ge).op).hom
              ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.c.app (op W3)).hom s3)) = s2' := by
          have h1 : ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.map
                (homOfLE hW3eq.ge).op).hom
                ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.c.app (op W3)).hom s3)) =
              (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.map
                (homOfLE (Set.image_mono hW3eq.ge)).op).hom
                (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.map
                  ((ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.adjunction.counit.app W3).op).hom s3)) := rfl
          exact (by
            rw [h1]
            exact (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp _ _ _) s3).symm :
            ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.map
              (homOfLE hW3eq.ge).op).hom
              ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.c.app (op W3)).hom s3)) =
            (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.map
              (((ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.adjunction.counit.app W3).op ≫ (homOfLE (Set.image_mono hW3eq.ge)).op)).hom s3)).trans (by
            erw [show ((ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V)).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.adjunction.counit.app W3).op ≫ (homOfLE (Set.image_mono hW3eq.ge)).op =
                eqToHom (congrArg op (show W3 =
                  ⟨Subtype.val '' W2'.carrier, _⟩ from rfl)) from Subsingleton.elim _ _,
              CategoryTheory.eqToHom_map,
              heqToHomcastT (show W3 = ⟨Subtype.val '' W2'.carrier, _⟩ from rfl) s3]
            exact rfl)
        have h2 : (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.stalkMap
              ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)).hom
              ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
                (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.base
                  ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)) (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, rfl⟩)
                s3) =
            ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
              (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ W2' ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)
              (by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof) s2' := by
          calc (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.stalkMap
                ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)).hom
                ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
                  (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.base
                    ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz))
                  (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, rfl⟩)
                  s3)
              = ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ
                ((Opens.map ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.base).obj W3) ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) _
                ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.c.app (op W3)).hom s3) :=
              LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _
          _ = ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ W2' ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) _
                ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.map
                  (homOfLE hW3eq.ge).op).hom
                  ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                    (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.c.app (op W3)).hom s3)) :=
              (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ_res_apply
                (homOfLE hW3eq.ge) _ _ _).symm
          _ = ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ W2' ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)
                (by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof) s2' :=
              congrArg _ hsec
        have h1' : ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.stalkMap wUz).hom
              (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ W2' ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)
                (by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof) s2') =
            (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ W2 wUz
              hw2proof s2 := by
          have hsec1'cast : cast (congrArg (fun W => ↥((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj (op W))) hW2eq)
              (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.c.app (op W2')).hom s2') =
              s2 := by
            have hcastcast : ∀ {A B C : Type} (h1 : A = B) (h2 : B = C) (a : A),
                cast h2 (cast h1 a) = cast (h1.trans h2) a := by
              intro A B C h1 h2 a
              subst h1
              subst h2
              rfl
            have ht : (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.c.app (op W2')).hom s2') =
                (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom ≫ (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom).c.app (op W2)).hom s2 := rfl
            have hcompι : (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom ≫ (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom =
                𝟙 (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace := by
              calc (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom ≫ (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom
                  = (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom ≫ (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv).toLRSHom) := rfl
              _ = 𝟙 (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace :=
                    congrArg ComplexAnalytic.AnalyticSpace.Hom.toLRSHom (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom_inv_id
            rw [ht, PresheafedSpace.congr_app (congrArg LocallyRingedSpace.Hom.toHom hcompι)]
            show cast (congrArg (fun W => ↥((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.obj (op W))) hW2eq)
                (((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.map
                  (eqToHom (congrArg op hW2eq.symm))).hom s2) = s2
            rw [CategoryTheory.eqToHom_map, heqToHomcast hW2eq.symm s2, hcastcast]
            exact rfl
          calc ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.stalkMap wUz).hom
                (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                  (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ W2' ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)
                  (by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof) s2')
              = (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ
                  ((Opens.map (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base).obj W2') wUz _
                  (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.c.app (op W2')).hom s2') :=
                LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _
          _ = (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ W2 wUz
                hw2proof
                (((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.map
                  (homOfLE hW2eq.ge).op).hom
                  (((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.c.app (op W2')).hom s2')) :=
              (((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ_res_apply
                (homOfLE hW2eq.ge) wUz hw2proof _).symm)
          _ = (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ W2 wUz
                hw2proof s2 :=
              congrArg _ (by
                rw [show (homOfLE hW2eq.ge).op =
                    eqToHom (congrArg op hW2eq) from Subsingleton.elim _ _,
                  CategoryTheory.eqToHom_map, heqToHomcast hW2eq _]
                exact hsec1'cast)
        have hmapgerm : ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.stalkMap
              wUz).hom
              ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
                ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz)
                (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, h1m.symm⟩)
                s3) =
            (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ W2 wUz
              hw2proof s2 := by
          have hstalkcast : ∀ {φ ψ : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace ⟶
                (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace} (h : φ = ψ)
              (x : ↥((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.stalk (φ.base wUz))),
              (φ.stalkMap wUz).hom x =
                (ψ.stalkMap wUz).hom (RingEquiv.cast
                  (R := fun t => ↥((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.stalk t))
                  (congrArg (fun φ => φ.base wUz) h) x) := by
            intro φ ψ h x
            subst h
            rfl
          calc ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.stalkMap wUz).hom
                ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
                  ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz)
                  (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, h1m.symm⟩) s3)
              = ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.stalkMap wUz).hom
                  ((((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.stalkMap
                    ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)).hom
                    ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
                      (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict
                        (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)) (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, rfl⟩) s3)) := by
                erw [← hcastgerm2 h1m]
                exact (hstalkcast hfact _).trans
                  (ConcreteCategory.congr_hom (LocallyRingedSpace.stalkMap_comp
                    (f := (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom)
                    (g := ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).ofRestrict (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLRSHom) wUz) _)
                exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, h1m.symm⟩
          _ = ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.stalkMap wUz).hom
                  (((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).restrict
                    (ComplexAnalytic.analytificationOpenImmersionPreimage ((schemeLFTOfOverComplex Y hLFT).restrictι V))).toLocallyRingedSpace.presheaf.germ W2' ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz)
                    (by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof) s2') :=
              congrArg (fun g => ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.stalkMap wUz).hom g) h2
          _ = (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ
                  W2 wUz hw2proof s2 := h1'
        refine ⟨W3, ?_, s3, ?_, ?_⟩
        · exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, by rw [← hwUz]; exact h1m.symm⟩
        · rw [RingEquiv.symm_apply_eq]
          calc (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ
                W2 wUz hw2proof s2
              = ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.stalkMap wUz).hom
                  ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ
                    W3 ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base wUz)
                    (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, h1m.symm⟩) s3) := hmapgerm.symm
            _ = E2 ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ
                  W3 (q.base zC) (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, by rw [← hwUz]; exact h1m.symm⟩) s3) := by
                  rw [hE2apply]
                  exact congrArg (fun g => ((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.stalkMap wUz).hom g) (hcastgerm2 hwUz.symm _ _ s3).symm
        · have hgerm2 : (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ
                ((Opens.map (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.base).obj
                  W3) wUz (by exact ⟨(ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz, by show (ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).inv.toLRSHom.base ((ComplexAnalytic.analytificationOpenImmersionIso ((schemeLFTOfOverComplex Y hLFT).restrictι V)).hom.toLRSHom.base wUz) ∈ W2; rw [hbase wUz]; exact hw2proof, h1m.symm⟩)
                (((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.c.app
                  (op W3)).hom s3) =
              (ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ W2 wUz
                hw2proof s2 :=
            (LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _).symm.trans hmapgerm
          obtain ⟨W2'', hw2'', i1, i2, hres⟩ :=
            TopCat.Presheaf.germ_eq _ wUz _ _ _ _ hgerm2
          rw [show i1 = homOfLE i1.le from Subsingleton.elim _ _,
            show i2 = homOfLE i2.le from Subsingleton.elim _ _] at hres
          filter_upwards [W2''.isOpen.mem_nhds hw2''] with u hu huW3 hu2
          have hv1 : ComplexAnalytic.AnalyticSpace.eval _ u (i1.le hu)
                (((ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom.c.app
                  (op W3)).hom s3) =
              ComplexAnalytic.AnalyticSpace.eval _ u (i2.le hu) s2 := by
            rw [← hevalres i1.le u hu, ← hevalres i2.le u hu]
            exact congrArg _ hres
          rwa [ComplexAnalytic.AnalyticSpace.eval_c_app
            (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).toLRSHom
            (ComplexAnalytic.analytification.map ((schemeLFTOfOverComplex Y hLFT).restrictι V)).isCLinear] at hv1
      obtain ⟨W3, hzW3, s3, hstep3, hs3val⟩ := step3
      set qsec : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj
          (op ((Opens.map q.base).obj W3)) :=
        ((q.c.app (op W3)).hom s3) with hqsecdef
      have hval : ∀ᶠ w in 𝓝 zC, ∀ (h1 : w ∈ (Opens.map q.base).obj W3)
          (h2 : w ∈ (⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
            Opens (TopCat.of (ComplexPoint Y)))),
          qsec ⟨w, h1⟩ =
            (fun w : ↥(⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ :
                Opens (TopCat.of (ComplexPoint Y))) =>
              OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f) ⟨w, h2⟩ :=
        comparisonStalkHvalAux hLFT V g' q hqC isoAn zC hyV' x wUOf hwUOf wUz hwUz yGOf
          hy_eq hbasePtGen hWopen f s1 hs1def s2 hs2def s3 qsec hqsecdef hs3val
      calc ε' ((complexSpace _).presheaf.germ U₀ a haU₀ f)
          = (q.stalkMap zC).hom (E2.symm (E1
              (((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom
                ((complexSpace _).presheaf.germ U₀
                  ((ComplexAnalytic.analytificationIncl g').base yG)
                  (show (ComplexAnalytic.analytificationIncl g').base yG ∈ U₀ from (hinclbase.trans hbpz).symm ▸ haU₀) f)))) := by
            rw [hε'apply, hE0germU]
        _ = (q.stalkMap zC).hom (E2.symm
              ((ComplexAnalytic.analytification.obj ((schemeLFTOfOverComplex Y hLFT).restrict V)).toLocallyRingedSpace.presheaf.germ
                W2 wUz hw2proof s2)) := by rw [step2]
        _ = (q.stalkMap zC).hom
              ((ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.presheaf.germ W3
                (q.base zC) hzW3 s3) := by rw [hstep3]
        _ = (complexPointLocallyRingedSpace Y m).presheaf.germ
              ((Opens.map q.base).obj W3) zC hzW3
              ((q.c.app (op W3)).hom s3) :=
            LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _
        _ = (complexPointLocallyRingedSpace Y m).presheaf.germ
              ⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ zC
              ⟨hyV', by rw [hx_z]; exact haU₀⟩
              ⟨fun w => OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f, hgcont⟩ := by
            obtain ⟨t, htP, htopen, hzt⟩ := mem_nhds_iff.mp hval
            set W' : Opens (TopCat.of (ComplexPoint Y)) :=
              ⟨t, htopen⟩ ⊓ ((Opens.map q.base).obj W3) ⊓
                ⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ with hW'def
            have hzW' : zC ∈ W' :=
              ⟨⟨hzt, hzW3⟩, ⟨hyV', by rw [hx_z]; exact haU₀⟩⟩
            have hreseq : (complexPointLocallyRingedSpace Y m).presheaf.map
                  (homOfLE (le_trans inf_le_left inf_le_right :
                    W' ≤ (Opens.map q.base).obj W3)).op
                  ((q.c.app (op W3)).hom s3) =
                (complexPointLocallyRingedSpace Y m).presheaf.map
                  (homOfLE (inf_le_right :
                    W' ≤ ⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩)).op
                  ⟨fun w => OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f, hgcont⟩ := by
              apply Subtype.ext
              funext ⟨w, hw⟩
              exact htP hw.1.1 _ _
            calc (complexPointLocallyRingedSpace Y m).presheaf.germ
                  ((Opens.map q.base).obj W3) zC hzW3
                  ((q.c.app (op W3)).hom s3)
                = (complexPointLocallyRingedSpace Y m).presheaf.germ W' zC hzW'
                    ((complexPointLocallyRingedSpace Y m).presheaf.map
                      (homOfLE (le_trans inf_le_left inf_le_right)).op
                      ((q.c.app (op W3)).hom s3)) :=
                  ((complexPointLocallyRingedSpace Y m).presheaf.germ_res_apply
                    _ zC hzW' _).symm
              _ = (complexPointLocallyRingedSpace Y m).presheaf.germ W' zC hzW'
                    ((complexPointLocallyRingedSpace Y m).presheaf.map
                      (homOfLE inf_le_right).op
                      ⟨fun w => OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f, hgcont⟩) :=
                  congrArg _ hreseq
              _ = (complexPointLocallyRingedSpace Y m).presheaf.germ
                    ⟨{w | w.underlying ∈ V ∧ x w ∈ U₀}, hWopen⟩ zC
                    ⟨hyV', by rw [hx_z]; exact haU₀⟩
                    ⟨fun w => OkaRing.evalHom (show x w.1 ∈ U₀ from w.2.2) f, hgcont⟩ :=
                  (complexPointLocallyRingedSpace Y m).presheaf.germ_res_apply _ zC hzW' _
  exact hε'formula

/-- Bijectivity of the comparison stalk map, given a pointed submersive local presentation of
`Y` at `z`, a Psi local biholomorphism at the corresponding point preserving free coordinates,
and surjectivity of the pullback along the local complex chart onto the holomorphic stalk. -/
private theorem comparisonStalkBijectiveFromPsiAndChartProof
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom)
    (e : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.toTopCat
      ≃ₜ ComplexPoint Y)
    (q : complexPointLocallyRingedSpace Y m ⟶
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace)
    (hqbase : q.base = (TopCat.isoOfHomeo e).inv)
    (hcomp : q ≫ ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex Y hLFT) =
      complexPointEvaluationHom Y m)
    (z : complexPointLocallyRingedSpace Y m)
    (V : Y.left.Opens) (hVaff : IsAffineOpen V) (hyV : (z : ComplexPoint Y).underlying ∈ V)
    {n k : ℕ}
    (P : Algebra.SubmersivePresentation ℂ Γ(Y.left, V) (ULift.{0} (Fin n)) (Fin k))
    (hdim : n = m + k)
    (a : ULift.{0} (Fin n) → ℂ)
    (ha : ∀ i, a i = Point.evaluate V (P.val i) (z : ComplexPoint Y))
    (hrel : ∀ j, MvPolynomial.eval a (P.relation j) = 0)
    (hdet : (Matrix.of fun i j =>
        MvPolynomial.eval a (MvPolynomial.pderiv (P.map i) (P.relation j))).det ≠ 0)
    (hpsi : ∃ Ψ : OpenPartialHomeomorph (ULift.{0} (Fin n) → ℂ) (ULift.{0} (Fin n) → ℂ),
      a ∈ Ψ.source ∧
        (∀ x ∈ Ψ.source, ∀ j, (Ψ x) (P.map j) = MvPolynomial.eval x (P.relation j)) ∧
        (∀ x ∈ Ψ.source, ∀ i ∉ Set.range P.map, (Ψ x) i = x i) ∧
        AnalyticAt ℂ (Ψ : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ)) a ∧
        AnalyticAt ℂ (Ψ.symm : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ)) (Ψ a))
    (hsurjChart :
      let χ := ComplexPoint.localChart Y m (z : ComplexPoint Y)
      let χu : ComplexPoint Y → ULift.{0} (Fin m) → ℂ := fun w i => χ w i.down
      ∃ (φ : (complexSpace (ULift.{0} (Fin m))).presheaf.stalk (χu z) →+*
          (complexPointLocallyRingedSpace Y m).presheaf.stalk z),
        (∀ (U : Opens (ULift.{0} (Fin m) → ℂ)) (hU : χu z ∈ U) (f : OkaRing U),
          ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : (z : ComplexPoint Y) ∈ W)
            (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
            (∀ w ∈ W, w ∈ χ.source) ∧
            (∃ (hWU : ∀ w ∈ W, χu w ∈ U),
              ∀ w : W, g w = OkaRing.evalHom (hWU w.1 w.2) f) ∧
            φ ((complexSpace (ULift.{0} (Fin m))).presheaf.germ U (χu z) hU f) =
              (complexPointLocallyRingedSpace Y m).presheaf.germ W z hzW g) ∧
        Function.Surjective φ) :
    Function.Bijective (q.stalkMap z).hom := by
  classical
  obtain ⟨Ψ, haΨsrc, hΨdep, hΨfree, hΨan, hΨsymman⟩ := hpsi
  dsimp only at hsurjChart
  obtain ⟨φ, hφgerm, hφsurj⟩ := hsurjChart
  let zC : ComplexPoint Y := z
  let y : Y.left := zC.underlying
  have hyV' : y ∈ V := hyV
  let χ := ComplexPoint.localChart Y m zC
  let χu : ComplexPoint Y → ULift.{0} (Fin m) → ℂ := fun w i => χ w i.down
  have hzCsrc : zC ∈ χ.source := ComplexPoint.mem_localChart_source Y m zC
  -- Step B: transport the Oka analytification of `V` to the presented zero locus
  -- (adapted from the parent proof in `stalk_bijective.lean`, Steps B--C).
  let T := schemeLFTOfOverComplex Y hLFT
  set U : ComplexAnalytic.SchemeLFTℂ := T.restrict V with hUdef
  set g' : Fin k → MvPolynomial (ULift.{0} (Fin n)) ℂ := P.relation with hg'def
  have hker : ComplexAnalytic.presentationIdeal g' = P.ker :=
    P.span_range_relation_eq_ker
  let Epres : ComplexAnalytic.PresentedAlgebra n k g' ≃+* Γ(Y.left, V) :=
    (Ideal.quotEquivOfEq hker).trans P.quotientEquiv.toRingEquiv
  have hEpresC : ∀ c : ℂ, Epres (ComplexAnalytic.presentedAlgebraMap g' c)
      = algebraMap ℂ Γ(Y.left, V) c := by
    intro c
    show P.quotientEquiv.toRingEquiv
        (Ideal.quotEquivOfEq hker (ComplexAnalytic.presentedAlgebraMap g' c)) = _
    rw [show ComplexAnalytic.presentedAlgebraMap g' c
        = Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g')
          (MvPolynomial.C c) from rfl, Ideal.quotEquivOfEq_mk]
    simp [P.algebraMap_eq]
  letI : Algebra (ULift ℂ) Γ(V.toScheme, ⊤) := overSpecAlgebra U.obj ⊤
  let φΓ : CommRingCat.of (ULift ℂ) ⟶ CommRingCat.of Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤))
  let EΓ : Γ(V.toScheme, ⊤) ≃+* ComplexAnalytic.PresentedAlgebra n k g' :=
    V.topIso.commRingCatIsoToRingEquiv.trans Epres.symm
  have happU : algebraMap (ULift ℂ) Γ(V.toScheme, ⊤)
      = ((Scheme.Hom.appLE U.obj.hom ⊤ ⊤ (by simp)).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom := rfl
  have happLE : (Scheme.Hom.appLE U.obj.hom ⊤ ⊤ (by exact le_top)).hom
      = (U.obj.hom.appTop).hom := by
    have h := Scheme.Hom.appLE_eq_app U.obj.hom (U := ⊤)
    simp only [TopologicalSpace.Opens.map_top] at h
    exact congrArg CommRingCat.Hom.hom h
  have happU' : algebraMap (ULift ℂ) Γ(V.toScheme, ⊤)
      = (U.obj.hom.appTop).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom := by
    rw [happU, happLE]
  have happY : algebraMap ℂ Γ(Y.left, V)
      = ((Scheme.Hom.appLE Y.hom ⊤ V (by exact le_top)).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom := rfl
  have htop : ∀ c : ULift ℂ,
      V.topIso.commRingCatIsoToRingEquiv (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)
        = algebraMap ℂ Γ(Y.left, V) c.down := by
    intro c
    rw [happU']
    show V.topIso.hom.hom ((U.obj.hom.appTop).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c) = _
    rw [RingHom.comp_apply]
    show V.topIso.hom.hom ((V.ι ≫ T.obj.hom).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)) = _
    have hcomp := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop V.ι T.obj.hom)
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomp
    rw [hcomp]
    rw [← ConcreteCategory.comp_apply, Scheme.Opens.ι_appTop_topIso_hom]
    show Y.left.presheaf.map (homOfLE (by exact le_top : V ≤ ⊤)).op
        ((Y.hom ≫ Spec.map (CommRingCat.ofHom ULift.ringEquiv.toRingHom)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)) = _
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ULift.ringEquiv.toRingHom)) c
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
    rw [← hnat, happY]
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, happLE, RingHom.comp_apply,
      ULift.ringEquiv]
    show Y.left.presheaf.map (homOfLE (by exact le_top : V ≤ ⊤)).op
        ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c.down)) = _
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    try rfl
  have hEΓ : ∀ c : ULift ℂ, EΓ (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)
      = ComplexAnalytic.uliftAlgMap (ComplexAnalytic.presentedAlgebraMap g') c := by
    intro c
    have h1 : EΓ (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)
        = Epres.symm (algebraMap ℂ Γ(Y.left, V) c.down) := by
      show Epres.symm (V.topIso.commRingCatIsoToRingEquiv
        (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)) = _
      rw [htop]
    rw [h1]
    show Epres.symm (algebraMap ℂ Γ(Y.left, V) c.down)
      = ComplexAnalytic.presentedAlgebraMap g' c.down
    exact Epres.symm_apply_eq.mpr (hEpresC c.down).symm
  let e1 : ComplexAnalytic.specOver (CommRingCat.ofHom
        (ComplexAnalytic.uliftAlgMap (ComplexAnalytic.presentedAlgebraMap g')))
      ≅ ComplexAnalytic.specOver φΓ :=
    Over.isoMk (Spec.toLocallyRingedSpace.mapIso EΓ.toCommRingCatIso.op) (by
      change Spec.locallyRingedSpaceMap _ ≫ Spec.locallyRingedSpaceMap _ =
        Spec.locallyRingedSpaceMap _
      rw [← Spec.locallyRingedSpaceMap_comp]
      congr 1
      ext c
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      exact hEΓ c)
  haveI : IsAffine V.toScheme := hVaff
  let e2 : ComplexAnalytic.specOver φΓ ≅ ComplexAnalytic.schemeToOverSpec.obj U.obj :=
    Over.isoMk (Scheme.forgetToLocallyRingedSpace.mapIso (asIso V.toScheme.toSpecΓ).symm) (by
      rw [ComplexAnalytic.schemeToOverSpec_obj_hom]
      have hsch : (asIso V.toScheme.toSpecΓ).symm.hom ≫ U.obj.hom = Spec.map φΓ := by
        refine (Iso.inv_comp_eq (asIso V.toScheme.toSpecΓ)).mpr ?_
        calc U.obj.hom
            = U.obj.hom ≫ (Spec (CommRingCat.of (ULift.{0} ℂ))).toSpecΓ ≫
                Spec.map (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv := by
              simp only [← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
          _ = (U.obj.left.toSpecΓ ≫ Spec.map U.obj.hom.appTop) ≫
                Spec.map (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv :=
              congrArg (· ≫ Spec.map
                (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv)
                (Scheme.toSpecΓ_naturality U.obj.hom)
          _ = U.obj.left.toSpecΓ ≫ Spec.map φΓ := by
              rw [Category.assoc, ← Spec.map_comp]
              congr 2
              ext c
              show U.obj.hom.appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)
                = algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c
              rw [happU]
              show (U.obj.hom.app ⊤).hom
                  ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c) = _
              rw [happLE]
              rfl
      exact congrArg Scheme.Hom.toLRSHom hsch)
  let π' : ComplexAnalytic.AnalyticSpace.toOverSpec.obj
        (ComplexAnalytic.AnalyticSpace.analytification g')
      ⟶ ComplexAnalytic.schemeToOverSpec.obj U.obj :=
    ComplexAnalytic.analytificationToSpecOver g' ≫ e1.hom ≫ e2.hom
  have hπ' : ComplexAnalytic.IsAnalytification π' :=
    ((ComplexAnalytic.isAnalytification_analytificationToSpec g').of_iso e1).of_iso e2
  let isoAn : ComplexAnalytic.analytification.obj U
      ≅ ComplexAnalytic.AnalyticSpace.analytification g' :=
    ComplexAnalytic.IsAnalytification.isoOfIsAnalytification
      (ComplexAnalytic.isAnalytification_analytificationπ U) hπ'
  have hisoπ : ComplexAnalytic.AnalyticSpace.toOverSpec.map isoAn.hom ≫ π'
      = ComplexAnalytic.analytificationπ U :=
    ComplexAnalytic.IsAnalytification.isoOfIsAnalytification_hom_comp _ _
  -- Step C: points over general complex points of `V`, and evaluation coordinates.
  have hπwGen : ∀ w' : ComplexPoint Y,
      (ComplexAnalytic.analytificationπ T).left.base (q.base w') = w'.underlying := by
    intro w'
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun φ : complexPointLocallyRingedSpace Y m ⟶
        Y.left.toLocallyRingedSpace => φ.base) hcomp) w'
    have h3 : (ComplexAnalytic.analytificationπLRS T).base (q.base w')
        = (complexPointEvaluationHom Y m).base w' := h1
    rw [complexPointEvaluationHom_base] at h3
    exact h3
  haveI : IsOpenImmersion (T.restrictι V).hom.left :=
    inferInstanceAs (IsOpenImmersion V.ι)
  have hexists_wU : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V),
      ∃ wU, (ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.base wU
        = q.base w' := by
    intro w' hw'
    have hmem : q.base w' ∈
        ComplexAnalytic.analytificationOpenImmersionPreimage (T.restrictι V) := by
      have h2 : (ComplexAnalytic.analytificationπ T).left.base (q.base w') ∈
          ↑(ComplexAnalytic.opensRangeOver
            (ComplexAnalytic.schemeToOverSpec.map (T.restrictι V).hom)) := by
        rw [hπwGen]
        exact ⟨⟨w'.underlying, hw'⟩, rfl⟩
      exact h2
    have h2 : q.base w' ∈ Set.range (ComplexAnalytic.analytification.map
        (T.restrictι V)).toLRSHom.base := by
      rw [ComplexAnalytic.range_analytification_map]
      exact hmem
    exact h2
  choose wUOf hwUOf using hexists_wU
  set yGOf : ∀ (w' : ComplexPoint Y), w'.underlying ∈ V →
      ComplexAnalytic.AnalyticSpace.analytification g' :=
    fun w' hw' => isoAn.hom.toLRSHom.base (wUOf w' hw') with hyGOfdef
  set x : ComplexPoint Y → (ULift.{0} (Fin n) → ℂ) :=
    fun w' i => Point.evaluate V (P.val i) w' with hxdef
  have hx_z : x zC = a := funext fun i => (ha i).symm
  have hevGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V) (s : Γ(Y.left, V)),
      Point.evaluate V s w' =
        ((Y.left.presheaf.germ V w'.underlying hw') ≫ w'.stalkHom).hom s := by
    intro w' hw' s
    simp only [Point.evaluate, dif_pos hw']
    rfl
  have hevAlgGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V) (c : ℂ),
      Point.evaluate V (algebraMap ℂ Γ(Y.left, V) c) w' = c := by
    intro w' hw' c
    have happ : algebraMap ℂ Γ(Y.left, V) c
        = Y.left.presheaf.map (homOfLE (by simp : V ≤ Y.hom ⁻¹ᵁ ⊤)).op
            ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := rfl
    let fY : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
      Over.homMk Y.hom (by simp)
    have hmap : Point.map fY w' = 𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) :=
      Comma.hom_ext _ _ (Over.w w') (Subsingleton.elim _ _)
    rw [happ, ← Point.evaluate_res (by simp : V ≤ Y.hom ⁻¹ᵁ ⊤)
      ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) w' hw']
    calc Point.evaluate (Y.hom ⁻¹ᵁ ⊤)
          ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) w'
        = Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
            (Point.map fY w') := by
          refine Eq.trans ?_ (Point.evaluate_map fY ⊤
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) w').symm
          congr
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            ((Over.Hom.left (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
          rw [hmap]
          exact ComplexPoint.evaluate_top_eq_appTop _ _
      _ = c := by
          simp
  have hevalGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V)
      (p : MvPolynomial (ULift.{0} (Fin n)) ℂ),
      Point.evaluate V (MvPolynomial.aeval P.val p) w'
        = MvPolynomial.eval (x w') p := by
    intro w' hw' p
    simp only [hxdef, hevGen w' hw']
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      rw [← hevGen w' hw']
      exact hevAlgGen w' hw' c
    | add p q hp hq => simp only [map_add, MvPolynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X, hp]
  -- Continuity of the evaluation coordinates on `overOpen V`.
  have hxcontC : ∀ (w₀ : ComplexPoint Y) (hw₀ : w₀.underlying ∈ V)
      (i : ULift.{0} (Fin n)),
      ContinuousAt (fun w => Point.evaluate V (P.val i) w) w₀ := by
    intro w₀ hw₀ i
    have hw₀src : w₀ ∈ (ComplexPoint.localChart Y m w₀).source :=
      ComplexPoint.mem_localChart_source Y m w₀
    have han := ComplexPoint.analyticAt_localChart_symm_evaluate (X := Y) (d := m) w₀
      (w := ComplexPoint.localChart Y m w₀ w₀)
      ((ComplexPoint.localChart Y m w₀).map_source hw₀src) V (P.val i)
      (by rw [(ComplexPoint.localChart Y m w₀).left_inv hw₀src]; exact hw₀)
    have hχcont : ContinuousAt (ComplexPoint.localChart Y m w₀) w₀ :=
      (ComplexPoint.localChart Y m w₀).continuousAt hw₀src
    have hcomp : ContinuousAt
        (fun w => Point.evaluate V (P.val i) ((ComplexPoint.localChart Y m w₀).symm
          (ComplexPoint.localChart Y m w₀ w))) w₀ :=
      han.continuousAt.comp hχcont
    refine hcomp.congr ?_
    filter_upwards [(ComplexPoint.localChart Y m w₀).open_source.mem_nhds hw₀src]
      with w hw
    rw [(ComplexPoint.localChart Y m w₀).left_inv hw]
  have hxcontAt : ContinuousAt x zC :=
    continuousAt_pi.mpr fun i => hxcontC zC hyV' i
  have hxcontOn : ContinuousOn x (Point.overOpen V) := by
    rw [(Point.isOpen_overOpen V).continuousOn_iff]
    intro w₀ hw₀
    exact continuousAt_pi.mpr fun i => hxcontC w₀ hw₀ i
  have hEpres : ∀ p : MvPolynomial (ULift.{0} (Fin n)) ℂ,
      Epres (Ideal.Quotient.mk _ p) = MvPolynomial.aeval P.val p := by
    intro p
    show P.quotientEquiv.toRingEquiv (Ideal.quotEquivOfEq hker (Ideal.Quotient.mk _ p)) = _
    rw [Ideal.quotEquivOfEq_mk]
    simp [P.algebraMap_eq]
  have hπ'left : π'.left =
      ComplexAnalytic.analytificationToSpec g' ≫ e1.hom.left ≫ e2.hom.left := by
    show (ComplexAnalytic.analytificationToSpecOver g' ≫ e1.hom ≫ e2.hom).left = _
    rw [Over.comp_left, Over.comp_left, ComplexAnalytic.analytificationToSpecOver_left]
    rfl
  have hEΓX : ∀ i : ULift.{0} (Fin n),
      EΓ.toRingHom (V.topIso.inv (P.val i)) =
        Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g') (MvPolynomial.X i) := by
    intro i
    have htop' : V.topIso.commRingCatIsoToRingEquiv (V.topIso.inv (P.val i)) = P.val i := by
      change V.topIso.hom.hom (V.topIso.inv.hom (P.val i)) = P.val i
      rw [← ConcreteCategory.comp_apply]
      exact ConcreteCategory.congr_hom (CategoryTheory.Iso.inv_hom_id V.topIso) (P.val i)
    show Epres.symm (V.topIso.commRingCatIsoToRingEquiv (V.topIso.inv (P.val i))) = _
    rw [htop']
    have h1 := hEpres (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at h1
    exact (RingEquiv.symm_apply_eq Epres).mpr h1.symm
  have hbasePtGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V),
      ComplexAnalytic.basePt g' (yGOf w' hw') = x w' := by
    intro w' hw'
    let evV' : Γ(Y.left, V) →+* ℂ :=
      ((Y.left.presheaf.germ V w'.underlying hw') ≫ w'.stalkHom).hom
    have hevAlg' : ∀ c : ℂ, evV' (algebraMap ℂ Γ(Y.left, V) c) = c :=
      fun c => (hevGen w' hw' _).symm.trans (hevAlgGen w' hw' c)
    have hπUwU : (ComplexAnalytic.analytificationπLRS U).base (wUOf w' hw') =
        ⟨w'.underlying, hw'⟩ := by
      refine Subtype.ext ?_
      have hnat := ConcreteCategory.congr_hom
          (congrArg (fun φ : ComplexAnalytic.AnalyticSpace.toOverSpec.obj
              (ComplexAnalytic.analytification.obj U) ⟶
              ComplexAnalytic.schemeToOverSpec.obj T.obj => φ.left.base)
            (ComplexAnalytic.analytificationπ_naturality (T.restrictι V))) (wUOf w' hw')
      have hleft : (ComplexAnalytic.analytificationπ T).left.base
          ((ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.base (wUOf w' hw')) =
          w'.underlying := by
        rw [hwUOf w' hw', hπwGen]
      change (ComplexAnalytic.analytificationπ T).left.base
          ((ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.base (wUOf w' hw'))
        = (T.restrictι V).hom.left.base
            ((ComplexAnalytic.analytificationπ U).left.base (wUOf w' hw')) at hnat
      rw [hleft] at hnat
      have hr : (T.restrictι V).hom.left = V.ι :=
        ComplexAnalytic.SchemeLFTℂ.restrictι_hom_left (X := T) (U := V)
      rw [hr] at hnat
      exact hnat.symm
    have hπ'base : π'.left.base (yGOf w' hw') =
        (ComplexAnalytic.analytificationπLRS U).base (wUOf w' hw') := by
      have hleft : isoAn.hom.toLRSHom ≫ π'.left =
          ComplexAnalytic.analytificationπLRS U :=
        congrArg Over.Hom.left hisoπ
      have h1 := congrArg
          (fun φ : (ComplexAnalytic.analytification.obj U).toLocallyRingedSpace ⟶
              (ComplexAnalytic.schemeToOverSpec.obj U.obj).left => φ.base (wUOf w' hw')) hleft
      change π'.left.base (isoAn.hom.toLRSHom.base (wUOf w' hw')) =
          (ComplexAnalytic.analytificationπLRS U).base (wUOf w' hw') at h1
      exact h1
    have hpeel : π'.left.base (yGOf w' hw') =
        e2.hom.left.base (e1.hom.left.base
          ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw'))) := by
      rw [hπ'left]
      rfl
    have htoSpecBase :
        (ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw') =
          PrimeSpectrum.comap EΓ.symm.toRingHom
            (V.toScheme.isoSpec.hom.base
              ((ComplexAnalytic.analytificationπLRS U).base (wUOf w' hw'))) := by
      have hmid : V.toScheme.isoSpec.hom.base
            ((ComplexAnalytic.analytificationπLRS U).base (wUOf w' hw')) =
          e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw')) := by
        have h := congrArg (V.toScheme.isoSpec.hom.base) (hπ'base.symm.trans hpeel)
        refine Eq.trans h ?_
        change (V.toScheme.isoSpec.inv ≫ V.toScheme.isoSpec.hom).base
            (e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw'))) = _
        rw [CategoryTheory.Iso.inv_hom_id]
        rfl
      have he1base :
          e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw')) =
            PrimeSpectrum.comap EΓ.toRingHom
              ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw')) := rfl
      have hcomap :
          PrimeSpectrum.comap EΓ.symm.toRingHom
              (PrimeSpectrum.comap EΓ.toRingHom
                ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw'))) =
            (ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw') := by
        refine (PrimeSpectrum.comap_comp_apply EΓ.symm.toRingHom EΓ.toRingHom _).symm.trans ?_
        rw [RingEquiv.toRingHom_comp_symm_toRingHom, PrimeSpectrum.comap_id]
      exact hcomap.symm.trans
        (congrArg (PrimeSpectrum.comap EΓ.symm.toRingHom) (hmid.trans he1base)).symm
    funext i
    have hxi : x w' i = evV' (P.val i) := hevGen w' hw' _
    have hvan : evV' (P.val i - algebraMap ℂ Γ(Y.left, V) (x w' i)) = 0 := by
      simp [map_sub, hevAlg', hxi]
    have hin : Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g')
          (MvPolynomial.X i - MvPolynomial.C (x w' i)) ∈
        ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw')).asIdeal := by
      set pSpec := V.toScheme.isoSpec.hom.base
          ((ComplexAnalytic.analytificationπLRS U).base (wUOf w' hw')) with hpSpecdef
      have hreduce :
          EΓ.symm.toRingHom
              (Ideal.Quotient.mk _ (MvPolynomial.X i - MvPolynomial.C (x w' i))) ∈
            pSpec.asIdeal →
          Ideal.Quotient.mk _ (MvPolynomial.X i - MvPolynomial.C (x w' i)) ∈
            ((ComplexAnalytic.analytificationToSpec g').base (yGOf w' hw')).asIdeal := by
        intro h
        rw [htoSpecBase]
        have hasI := PrimeSpectrum.comap_asIdeal (f := EΓ.symm.toRingHom) pSpec
        change _ ∈ (PrimeSpectrum.comap EΓ.symm.toRingHom pSpec).asIdeal
        rw [hasI]
        exact (Ideal.mem_comap (f := EΓ.symm.toRingHom)).mpr h
      refine hreduce ?_
      have hx : EΓ.symm (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          V.topIso.inv (P.val i) :=
        (RingEquiv.symm_apply_eq EΓ).mpr (hEΓX i).symm
      have hc : EΓ.symm (Ideal.Quotient.mk _ (MvPolynomial.C (x w' i))) =
          V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (x w' i)) := by
        have h1 : EΓ (V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (x w' i))) =
            Ideal.Quotient.mk _ (MvPolynomial.C (x w' i)) := by
          have htop'' : V.topIso.commRingCatIsoToRingEquiv
              (V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (x w' i))) =
            algebraMap ℂ Γ(Y.left, V) (x w' i) := by
            change V.topIso.hom.hom (V.topIso.inv.hom _) = _
            rw [← ConcreteCategory.comp_apply]
            exact ConcreteCategory.congr_hom (CategoryTheory.Iso.inv_hom_id V.topIso) _
          show Epres.symm (V.topIso.commRingCatIsoToRingEquiv
              (V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (x w' i)))) = _
          rw [htop'']
          exact (RingEquiv.symm_apply_eq Epres).mpr (hEpresC (x w' i)).symm
        exact (RingEquiv.symm_apply_eq EΓ).mpr h1.symm
      have hsec : EΓ.symm.toRingHom
            (Ideal.Quotient.mk _ (MvPolynomial.X i - MvPolynomial.C (x w' i))) =
          V.topIso.inv (P.val i - algebraMap ℂ Γ(Y.left, V) (x w' i)) := by
        have hmk :
            Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g')
                (MvPolynomial.X i - MvPolynomial.C (x w' i)) =
              Ideal.Quotient.mk _ (MvPolynomial.X i) -
                Ideal.Quotient.mk _ (MvPolynomial.C (x w' i)) :=
          map_sub (Ideal.Quotient.mk _) _ _
        rw [hmk]
        change EΓ.symm (_ - _) = V.topIso.inv.hom (_ - _)
        rw [map_sub, hx, hc, map_sub]
      rw [hsec, show pSpec = V.toScheme.isoSpec.hom.base ⟨w'.underlying, hw'⟩ from
        congrArg (V.toScheme.isoSpec.hom.base) hπUwU]
      set diff : Γ(Y.left, V) :=
        P.val i - algebraMap ℂ Γ(Y.left, V) (x w' i) with hdiffdef
      set r : Γ(V.toScheme, ⊤) := V.topIso.inv diff with hrdef
      have hpt :
          V.toScheme.isoSpec.hom.base ⟨w'.underlying, hw'⟩ =
            V.toScheme.toLocallyRingedSpace.toΓSpecFun ⟨w'.underlying, hw'⟩ := by
        rw [Scheme.isoSpec_hom]
        rfl
      rw [hpt]
      by_contra hn
      have hnotin : r ∉
          (V.toScheme.toLocallyRingedSpace.toΓSpecFun ⟨w'.underlying, hw'⟩).asIdeal := hn
      have hu : IsUnit (V.toScheme.presheaf.Γgerm ⟨w'.underlying, hw'⟩ r) :=
        (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk
          (X := V.toScheme.toLocallyRingedSpace) r ⟨w'.underlying, hw'⟩).mp hnotin
      have hgermY :
          (V.stalkIso ⟨w'.underlying, hw'⟩).hom
              (V.toScheme.presheaf.Γgerm ⟨w'.underlying, hw'⟩ r) =
            Y.left.presheaf.germ V w'.underlying hw' diff := by
        have he : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
          intro x _; exact x.property
        have happ : V.ι.appLE V ⊤ he = V.topIso.inv := by
          rw [Scheme.Opens.ι_appLE]
          simp only [Scheme.Opens.topIso]
          congr 1
        have hsm :
            (V.ι.stalkMap ⟨w'.underlying, hw'⟩).hom
                (Y.left.presheaf.germ V w'.underlying hw' diff) =
              V.toScheme.presheaf.germ ⊤ ⟨w'.underlying, hw'⟩ trivial r := by
          have h0 := Scheme.Hom.germ_stalkMap_apply (f := V.ι) V ⟨w'.underlying, hw'⟩ hw' diff
          refine h0.trans ?_
          have hres' := (TopCat.Presheaf.germ_res_apply V.toScheme.presheaf
              (homOfLE he) ⟨w'.underlying, hw'⟩ trivial (V.ι.app V diff)).symm
          refine hres'.trans ?_
          have happLE : (V.toScheme.presheaf.map (homOfLE he).op).hom (V.ι.app V diff) =
              V.topIso.inv.hom diff := by
            change (V.ι.appLE V ⊤ he).hom diff = V.topIso.inv.hom diff
            rw [happ]
          exact congrArg
            (fun s => V.toScheme.presheaf.germ ⊤ ⟨w'.underlying, hw'⟩ trivial s) happLE
        have hinv :
            (V.stalkIso ⟨w'.underlying, hw'⟩).inv.hom
                (Y.left.presheaf.germ V w'.underlying hw' diff) =
              V.toScheme.presheaf.Γgerm ⟨w'.underlying, hw'⟩ r := by
          rw [Scheme.Opens.stalkIso_inv]
          exact hsm
        rw [← hinv]
        exact ConcreteCategory.congr_hom
          (CategoryTheory.Iso.inv_hom_id (V.stalkIso ⟨w'.underlying, hw'⟩)) _
      have hzero :
          w'.stalkHom.hom (Y.left.presheaf.germ V w'.underlying hw' diff) = 0 := by
        change evV' diff = 0
        exact hvan
      have hunitY : IsUnit (Y.left.presheaf.germ V w'.underlying hw' diff) := by
        rw [← hgermY]
        exact hu.map (V.stalkIso ⟨w'.underlying, hw'⟩).hom.hom
      haveI : IsLocalHom w'.stalkHom.hom := inferInstance
      exact absurd (isUnit_iff_ne_zero.mp (hunitY.map w'.stalkHom.hom))
        (by simp [hzero])
    have hmem :=
      (ComplexAnalytic.mem_analytificationToSpec_base_asIdeal_iff g' (yGOf w' hw') _).mp hin
    change MvPolynomial.eval (ComplexAnalytic.basePt g' (yGOf w' hw'))
        (MvPolynomial.X i - MvPolynomial.C (x w' i)) = 0 at hmem
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hmem
    exact sub_eq_zero.mp hmem
  -- Free-coordinate reindexing and the transported stalk maps.
  have hinj : Function.Injective P.map := by
    intro i i' h
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by funext j; simp only [Matrix.of_apply, h]))
  haveI : Fintype {i : ULift.{0} (Fin n) // i ∉ Set.range P.map} := Fintype.ofFinite _
  have hcardfree : Fintype.card {i : ULift.{0} (Fin n) // i ∉ Set.range P.map} = m := by
    have h1 : Fintype.card {i : ULift.{0} (Fin n) // i ∈ Set.range P.map} = k := by
      have he : Fintype.card {i : ULift.{0} (Fin n) // i ∈ Set.range P.map}
          = Fintype.card (Fin k) :=
        Fintype.card_congr (Equiv.ofInjective P.map hinj).symm
      rw [he, Fintype.card_fin]
    have h2 := Fintype.card_subtype_compl
      (p := fun i : ULift.{0} (Fin n) => i ∈ Set.range P.map)
    simp only [Fintype.card_ulift, Fintype.card_fin] at h2
    omega
  set η : ULift.{0} (Fin m) ≃ {i : ULift.{0} (Fin n) // i ∉ Set.range P.map} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_ulift, Fintype.card_fin, hcardfree])
    with hηdef
  set ξ' : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin m) → ℂ) :=
    fun t l => t (η l) with hξ'def
  set ξu : ComplexPoint Y → (ULift.{0} (Fin m) → ℂ) := fun w' => ξ' (x w') with hξudef
  set pt : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin n) → ℂ) :=
    fun yv i => if h : i ∈ Set.range P.map then (Ψ a) i else yv (η.symm ⟨i, h⟩) with hptdef
  set b : ULift.{0} (Fin m) → ℂ := ξu zC with hbdef
  set wUz := wUOf zC hyV' with hwUzdef
  set yG := yGOf zC hyV' with hyGdef
  have hwUz : (ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.base wUz
      = q.base z := hwUOf zC hyV'
  have hbpz : ComplexAnalytic.basePt g' yG = a := by
    have h1 := hbasePtGen zC hyV'
    rw [hx_z] at h1
    exact h1
  have hinclbase : (ComplexAnalytic.analytificationIncl g').base yG
      = ComplexAnalytic.basePt g' yG := rfl
  let isoRE : ∀ {X Y : CommRingCat.{0}} (f : X ⟶ Y) [CategoryTheory.IsIso f], X ≃+* Y :=
    fun f => { toFun := (CategoryTheory.asIso f).hom.hom
               invFun := (CategoryTheory.asIso f).inv.hom
               left_inv := fun s => by
                 rw [← ConcreteCategory.comp_apply]
                 exact ConcreteCategory.congr_hom
                   (CategoryTheory.Iso.hom_inv_id (CategoryTheory.asIso f)) s
               right_inv := fun s => by
                 rw [← ConcreteCategory.comp_apply]
                 exact ConcreteCategory.congr_hom
                   (CategoryTheory.Iso.inv_hom_id (CategoryTheory.asIso f)) s
               map_mul' := fun x y => map_mul _ _ _
               map_add' := fun x y => map_add _ _ _ }
  haveI : CategoryTheory.IsIso
      ((ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.stalkMap wUz) :=
    ComplexAnalytic.isIso_stalkMap_analytification_map_restrictι T V wUz
  haveI : CategoryTheory.IsIso isoAn.hom.toLRSHom :=
    inferInstanceAs (CategoryTheory.IsIso
      (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.map isoAn.hom))
  haveI : CategoryTheory.IsIso (isoAn.hom.toLRSHom.stalkMap wUz) := inferInstance
  set E1 : ((ComplexAnalytic.AnalyticSpace.analytification g').presheaf.stalk yG) ≃+*
      ((ComplexAnalytic.analytification.obj U).toLocallyRingedSpace.presheaf.stalk wUz) :=
    isoRE (isoAn.hom.toLRSHom.stalkMap wUz) with hE1def
  set E2 : ((ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.presheaf.stalk
        (q.base z)) ≃+*
      ((ComplexAnalytic.analytification.obj U).toLocallyRingedSpace.presheaf.stalk wUz) :=
    (RingEquiv.cast (R := fun t =>
      ↥((ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.presheaf.stalk t))
      hwUz.symm).trans
      (isoRE ((ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.stalkMap wUz))
    with hE2def
  set β' : ((ComplexAnalytic.AnalyticSpace.analytification g').presheaf.stalk yG) →+*
      ((complexPointLocallyRingedSpace Y m).presheaf.stalk z) :=
    (q.stalkMap z).hom.comp (E2.symm.toRingHom.comp E1.toRingHom) with hβ'def
  set E0 : ((complexSpace (ULift.{0} (Fin n))).presheaf.stalk a) ≃+*
      ((complexSpace (ULift.{0} (Fin n))).presheaf.stalk
        ((ComplexAnalytic.analytificationIncl g').base yG)) :=
    RingEquiv.cast (R := fun t => ↥((complexSpace (ULift.{0} (Fin n))).presheaf.stalk t))
      (hinclbase.trans hbpz).symm with hE0def
  set ε' : ((complexSpace (ULift.{0} (Fin n))).presheaf.stalk a) →+*
      ((complexPointLocallyRingedSpace Y m).presheaf.stalk z) :=
    β'.comp (((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom.comp E0.toRingHom)
    with hε'def
  -- Germ congruence from agreement of section values near the point.
  have hgermcongr : ∀ {W1 W2 : Opens (TopCat.of (ComplexPoint Y))} {hz1 : zC ∈ W1}
      {hz2 : zC ∈ W2}
      (s1 : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W1))
      (s2 : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W2)),
      (∀ᶠ w in 𝓝 zC, ∀ (h1 : w ∈ W1) (h2 : w ∈ W2), s1 ⟨w, h1⟩ = s2 ⟨w, h2⟩) →
      (complexPointLocallyRingedSpace Y m).presheaf.germ W1 zC hz1 s1 =
        (complexPointLocallyRingedSpace Y m).presheaf.germ W2 zC hz2 s2 := by
    intro W1 W2 hz1 hz2 s1 s2 hval
    obtain ⟨t, htP, htopen, hzt⟩ := mem_nhds_iff.mp hval
    set W : Opens (TopCat.of (ComplexPoint Y)) := ⟨t, htopen⟩ ⊓ W1 ⊓ W2 with hWdef
    have hzW : zC ∈ W := ⟨⟨hzt, hz1⟩, hz2⟩
    have hle1 : W ≤ W1 := inf_le_left.trans inf_le_right
    have hle2 : W ≤ W2 := inf_le_right
    have hres : (complexPointLocallyRingedSpace Y m).presheaf.map (homOfLE hle1).op s1 =
        (complexPointLocallyRingedSpace Y m).presheaf.map (homOfLE hle2).op s2 := by
      apply Subtype.ext
      funext ⟨w, hw⟩
      exact htP hw.1.1 _ _
    calc (complexPointLocallyRingedSpace Y m).presheaf.germ W1 zC hz1 s1
        = (complexPointLocallyRingedSpace Y m).presheaf.germ W zC hzW
            ((complexPointLocallyRingedSpace Y m).presheaf.map (homOfLE hle1).op s1) :=
          ((complexPointLocallyRingedSpace Y m).presheaf.germ_res_apply
            (homOfLE hle1) zC hzW s1).symm
      _ = (complexPointLocallyRingedSpace Y m).presheaf.germ W zC hzW
            ((complexPointLocallyRingedSpace Y m).presheaf.map (homOfLE hle2).op s2) :=
          congrArg _ hres
      _ = (complexPointLocallyRingedSpace Y m).presheaf.germ W2 zC hz2 s2 :=
          (complexPointLocallyRingedSpace Y m).presheaf.germ_res_apply
            (homOfLE hle2) zC hzW s2
  have hgermcongrC : ∀ {W1 W2 : Opens (ULift.{0} (Fin n) → ℂ)} {ha1 : a ∈ W1} {ha2 : a ∈ W2}
      (s1 : OkaRing W1) (s2 : OkaRing W2),
      (∀ᶠ t in 𝓝 a, ∀ (h1 : t ∈ W1) (h2 : t ∈ W2),
        OkaRing.evalHom h1 s1 = OkaRing.evalHom h2 s2) →
      (complexSpace (ULift.{0} (Fin n))).presheaf.germ W1 a ha1 s1 =
        (complexSpace (ULift.{0} (Fin n))).presheaf.germ W2 a ha2 s2 := by
    intro W1 W2 ha1 ha2 s1 s2 hval
    obtain ⟨t, htP, htopen, hat⟩ := mem_nhds_iff.mp hval
    set W : Opens (ULift.{0} (Fin n) → ℂ) := ⟨t, htopen⟩ ⊓ W1 ⊓ W2 with hWdef
    have haW : a ∈ W := ⟨⟨hat, ha1⟩, ha2⟩
    have hle1 : W ≤ W1 := inf_le_left.trans inf_le_right
    have hle2 : W ≤ W2 := inf_le_right
    have hres : (complexSpace (ULift.{0} (Fin n))).presheaf.map (homOfLE hle1).op s1 =
        (complexSpace (ULift.{0} (Fin n))).presheaf.map (homOfLE hle2).op s2 := by
      apply Subtype.ext
      funext ⟨w, hw⟩
      exact htP hw.1.1 _ _
    calc (complexSpace (ULift.{0} (Fin n))).presheaf.germ W1 a ha1 s1
        = (complexSpace (ULift.{0} (Fin n))).presheaf.germ W a haW
            ((complexSpace (ULift.{0} (Fin n))).presheaf.map (homOfLE hle1).op s1) :=
          ((complexSpace (ULift.{0} (Fin n))).presheaf.germ_res_apply
            (homOfLE hle1) a haW s1).symm
      _ = (complexSpace (ULift.{0} (Fin n))).presheaf.germ W a haW
            ((complexSpace (ULift.{0} (Fin n))).presheaf.map (homOfLE hle2).op s2) :=
          congrArg _ hres
      _ = (complexSpace (ULift.{0} (Fin n))).presheaf.germ W2 a ha2 s2 :=
          (complexSpace (ULift.{0} (Fin n))).presheaf.germ_res_apply
            (homOfLE hle2) a haW s2
  -- A section of `OkaRing U` as a global function is analytic at points of `U`.
  have hOkaAn : ∀ {ι : Type} [Fintype ι] (U : Opens (ι → ℂ)) (f : OkaRing U) {x : ι → ℂ}
      (hx : x ∈ U),
      AnalyticAt ℂ (fun t => if h : t ∈ U then OkaRing.evalHom h f else 0) x := by
    intro ι _ U f x hx
    have h2 : AnalyticOn ℂ f.toGlobalFun U.carrier := f.2
    have h1 : AnalyticAt ℂ f.toGlobalFun x := h2.analyticAt (U.isOpen.mem_nhds hx)
    refine h1.congr ?_
    filter_upwards [U.isOpen.mem_nhds hx] with t ht
    calc (OkaRing.toGlobalFun U f) t = (OkaRing.toFun U f) ⟨t, ht⟩ :=
          Subtype.val_injective.extend_apply (OkaRing.toFun U f) 0 ⟨t, ht⟩
      _ = (if h : t ∈ U then OkaRing.evalHom h f else 0) := by
          split
          · rfl
          · contradiction
  have hε'formula : ∀ (U₀ : Opens (ULift.{0} (Fin n) → ℂ)) (haU₀ : a ∈ U₀) (f : OkaRing U₀),
      ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : zC ∈ W)
        (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
        (∀ w (hw : w ∈ W), ∃ hxU : x w ∈ U₀, g ⟨w, hw⟩ = OkaRing.evalHom hxU f) ∧
        ε' ((complexSpace (ULift.{0} (Fin n))).presheaf.germ U₀ a haU₀ f) =
          (complexPointLocallyRingedSpace Y m).presheaf.germ W z hzW g :=
    comparisonStalkEpsilonAux hLFT V P a g' q
      (ComplexAnalytic.IsCLinearHom.of_comp hcomp
        (smoothComplexPointEvaluationCLinear Y m hLFT)
        ComplexAnalytic.isCLinearHom_analytificationπLRS)
      isoAn zC hyV' x (fun w' i => rfl) hx_z hxcontOn wUOf hwUOf yGOf
      (fun w' hw' => rfl) hbasePtGen wUz hwUz yG hinclbase hbpz E0 hE0def rfl E1
      (fun s => rfl) E2 (fun s => rfl) ε' (fun s => rfl)
  have hT : ∃ Θ : OpenPartialHomeomorph (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ),
      Θ (χu zC) = b ∧
      AnalyticAt ℂ (Θ : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ)) (χu zC) ∧
      AnalyticAt ℂ (Θ.symm : (ULift.{0} (Fin m) → ℂ) → (ULift.{0} (Fin m) → ℂ))
        (Θ (χu zC)) ∧
      (∀ᶠ w in 𝓝 zC, Θ (χu w) = ξu w) ∧ (∀ᶠ w in 𝓝 zC, Θ.symm (ξu w) = χu w) ∧
      χu zC ∈ Θ.source ∧ b ∈ Θ.target :=
    comparisonStalkHTAux zC V hVaff hyV' P a hdet hinj x (fun w' i => rfl) hx_z hevGen hevalGen η ξu hξudef b hbdef
  obtain ⟨Θ, hΘb, hΘan, hΘsymman, hΘχ, hΘχsymm, hΘsrc, hbΘtgt⟩ := hT
  -- Coordinate division, iterated over dependent coordinates.
  have hdivgen : ∀ (s : Finset (Fin k)) (F : (ULift.{0} (Fin n) → ℂ) → ℂ),
      AnalyticAt ℂ F (Ψ a) →
      (∀ᶠ v in 𝓝 (Ψ a), (∀ j ∈ s, v (P.map j) = (Ψ a) (P.map j)) → F v = 0) →
      ∃ G : Fin k → (ULift.{0} (Fin n) → ℂ) → ℂ, (∀ j, AnalyticAt ℂ (G j) (Ψ a)) ∧
        F =ᶠ[𝓝 (Ψ a)] fun v => ∑ j ∈ s, (v (P.map j) - (Ψ a) (P.map j)) • G j v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro F hF hvan
      refine ⟨fun _ => 0, fun j => analyticAt_const, ?_⟩
      filter_upwards [hvan] with v hv
      rw [Finset.sum_empty]
      exact hv (fun j hj => absurd hj (Finset.notMem_empty j))
    | insert j₀ s hj₀ ih =>
      intro F hF hvan
      set F₁ : (ULift.{0} (Fin n) → ℂ) → ℂ :=
        fun v => F (Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) with hF₁def
      have hF₁an : AnalyticAt ℂ F₁ (Ψ a) := by
        have hfupdate : AnalyticAt ℂ F
            (Function.update (Ψ a) (P.map j₀) ((Ψ a) (P.map j₀))) := by
          simpa only [Function.update_eq_self] using hF
        exact AnalyticAt.comp_update hfupdate
      have hvan₁ : ∀ᶠ v in 𝓝 (Ψ a),
          (∀ j ∈ s, v (P.map j) = (Ψ a) (P.map j)) → F₁ v = 0 := by
        have htend : Filter.Tendsto
            (fun v => Function.update v (P.map j₀) ((Ψ a) (P.map j₀)))
            (𝓝 (Ψ a)) (𝓝 (Ψ a)) := by
          have hc : ContinuousAt
              (fun v => Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) (Ψ a) := by
            apply continuousAt_pi.mpr
            intro j
            by_cases hj : j = P.map j₀
            · subst hj
              apply ContinuousAt.congr continuousAt_const
              exact Filter.Eventually.of_forall fun v =>
                (Function.update_self (P.map j₀) ((Ψ a) (P.map j₀)) v).symm
            · apply ContinuousAt.congr ((continuous_apply j).continuousAt)
              exact Filter.Eventually.of_forall fun v =>
                (Function.update_of_ne hj ((Ψ a) (P.map j₀)) v).symm
          have hc2 : Filter.Tendsto (fun v => Function.update v (P.map j₀) ((Ψ a) (P.map j₀)))
              (𝓝 (Ψ a)) (𝓝 ((fun v => Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) (Ψ a))) :=
            hc
          simpa only [Function.update_eq_self] using hc2
        have h2 : ∀ᶠ v in 𝓝 (Ψ a), (∀ j ∈ insert j₀ s,
            (Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) (P.map j) =
              (Ψ a) (P.map j)) →
            F (Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) = 0 :=
          htend.eventually hvan
        filter_upwards [h2] with v hv hvs
        show F (Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) = 0
        apply hv
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact Function.update_self _ _ _
        · have hne : P.map j ≠ P.map j₀ := fun h => hj₀ ((hinj h) ▸ hjs)
          rw [Function.update_of_ne hne]
          exact hvs j hjs
      obtain ⟨G', hG'an, hF₁eq⟩ := ih F₁ hF₁an hvan₁
      obtain ⟨G₀, hG₀an, hsub⟩ := hF.exists_sub_update_eventuallyEq_coord_sub_smul (P.map j₀)
      refine ⟨Function.update G' j₀ G₀, ?_, ?_⟩
      · intro j
        by_cases hj : j = j₀
        · subst hj
          rw [Function.update_self]
          exact hG₀an
        · rw [Function.update_of_ne hj]
          exact hG'an j
      · filter_upwards [hF₁eq, hsub] with v hv1 hv2
        have hv1' : F (Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) =
            ∑ j ∈ s, (v (P.map j) - (Ψ a) (P.map j)) • G' j v := hv1
        have hsum : ∑ j ∈ insert j₀ s, (v (P.map j) - (Ψ a) (P.map j)) •
              (Function.update G' j₀ G₀) j v
            = (v (P.map j₀) - (Ψ a) (P.map j₀)) • G₀ v +
              ∑ j ∈ s, (v (P.map j) - (Ψ a) (P.map j)) • G' j v := by
          rw [Finset.sum_insert hj₀]
          congr 1
          · rw [Function.update_self]
          · apply Finset.sum_congr rfl
            intro j hj
            rw [Function.update_of_ne (fun h : j = j₀ => hj₀ (h ▸ hj))]
        rw [hsum]
        have hFv : F v = F (Function.update v (P.map j₀) ((Ψ a) (P.map j₀))) +
            (F v - F (Function.update v (P.map j₀) ((Ψ a) (P.map j₀)))) := by ring
        rw [hFv, hv2, hv1']
        ring
  -- Injectivity of `ε'` modulo the presentation ideal, via coordinate division.
  have hεinj : ∀ F : (complexSpace (ULift.{0} (Fin n))).presheaf.stalk a, ε' F = 0 →
      ∃ G : Fin k → (complexSpace (ULift.{0} (Fin n))).presheaf.stalk a,
        F = ∑ j, ComplexAnalytic.germOfMvPolynomial a (P.relation j) * G j := by
    intro F hF0
    obtain ⟨U₀, haU₀, f, hfF⟩ := (complexSpace (ULift.{0} (Fin n))).presheaf.exists_germ_eq F
    obtain ⟨W0, hzW0, gsec, hgsec, hε'F⟩ := hε'formula U₀ haU₀ f
    rw [← hfF, hε'F] at hF0
    have hsec0 : ∀ᶠ w in 𝓝 zC, ∀ hw : w ∈ W0, gsec ⟨w, hw⟩ = 0 := by
      set gsec' : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj
          (op W0) := gsec with hgsec'def
      have h0eq : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.germ
            W0 z hzW0 gsec' =
          (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.germ W0 z hzW0 0 := by
        show (complexPointLocallyRingedSpace Y m).presheaf.germ W0 z hzW0 gsec =
          (complexPointLocallyRingedSpace Y m).presheaf.germ W0 z hzW0 0
        rw [hF0]
        simp
      obtain ⟨W', hzW', iW', _, hres⟩ := TopCat.Presheaf.germ_eq _ z hzW0 hzW0 gsec' 0 h0eq
      filter_upwards [W'.isOpen.mem_nhds hzW'] with w hw hwW0
      have h1 : gsec ⟨w, hwW0⟩ =
          ((Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.map iW'.op
            gsec').val ⟨w, hw⟩ := rfl
      rw [h1, hres, map_zero]
      rfl
    set ffun : (ULift.{0} (Fin n) → ℂ) → ℂ :=
      fun t => if h : t ∈ U₀ then OkaRing.evalHom h f else 0 with hffundef
    have hffun_an : AnalyticAt ℂ ffun a := by
      have h2 : AnalyticOn ℂ f.toGlobalFun U₀.carrier := f.2
      have h1 : AnalyticAt ℂ f.toGlobalFun a := h2.analyticAt (U₀.isOpen.mem_nhds haU₀)
      refine h1.congr ?_
      filter_upwards [U₀.isOpen.mem_nhds haU₀] with t ht
      calc (OkaRing.toGlobalFun U₀ f) t = (OkaRing.toFun U₀ f) ⟨t, ht⟩ :=
            Subtype.val_injective.extend_apply (OkaRing.toFun U₀ f) 0 ⟨t, ht⟩
        _ = ffun t := by
            show (OkaRing.toFun U₀ f) ⟨t, ht⟩ =
              (if h : t ∈ U₀ then OkaRing.evalHom h f else 0)
            split
            · rfl
            · contradiction
    set ftilde : (ULift.{0} (Fin n) → ℂ) → ℂ := ffun ∘ Ψ.symm with hftildedef
    have hftildean : AnalyticAt ℂ ftilde (Ψ a) := by
      have h1 : AnalyticAt ℂ ffun (Ψ.symm (Ψ a)) := by
        rw [Ψ.left_inv haΨsrc]; exact hffun_an
      exact h1.comp hΨsymman
    have hslice : ∀ᶠ yv in 𝓝 b, ftilde (pt yv) = 0 := by
      set wOf : (ULift.{0} (Fin m) → ℂ) → ComplexPoint Y :=
        fun yv => χ.symm (Θ.symm yv ∘ fun i => ULift.up i) with hwOfdef
      have hΘsymmb : Θ.symm b = χu zC := by
        rw [← hΘb]
        exact Θ.left_inv hΘsrc
      have h1cont : ContinuousAt Θ.symm b := Θ.continuousAt_symm hbΘtgt
      have hwOf_tendsto : Filter.Tendsto wOf (𝓝 b) (𝓝 zC) := by
        have h2 : ContinuousAt (fun yv => Θ.symm yv ∘ fun i => ULift.up i) b :=
          continuousAt_pi.mpr (fun i =>
            (continuous_apply (ULift.up i)).continuousAt.comp h1cont)
        have h3 : ContinuousAt χ.symm (Θ.symm b ∘ fun i => ULift.up i) := by
          apply χ.continuousAt_symm
          rw [hΘsymmb]
          exact χ.map_source hzCsrc
        have hc : ContinuousAt wOf b :=
          ContinuousAt.comp (g := (χ.symm : (Fin m → ℂ) → ComplexPoint Y))
            (f := fun yv => Θ.symm yv ∘ fun i => ULift.up i) (x := b) h3 h2
        have hwOfb : wOf b = zC := by
          show χ.symm (Θ.symm b ∘ fun i => ULift.up i) = zC
          rw [hΘsymmb]
          exact χ.left_inv hzCsrc
        have hc2 : Filter.Tendsto wOf (𝓝 b) (𝓝 (wOf b)) := hc
        rwa [hwOfb] at hc2
      have hξwOf : ∀ᶠ yv in 𝓝 b, ξu (wOf yv) = yv := by
        have e1 : ∀ᶠ yv in 𝓝 b, yv ∈ Θ.target := Θ.open_target.mem_nhds hbΘtgt
        have e2 : ∀ᶠ yv in 𝓝 b, wOf yv ∈ χ.source :=
          hwOf_tendsto.eventually (χ.open_source.mem_nhds hzCsrc)
        have e3 : ∀ᶠ yv in 𝓝 b, Θ.symm yv ∘ (fun i => ULift.up i) ∈ χ.target := by
          have htend : Filter.Tendsto (fun yv => Θ.symm yv ∘ fun i => ULift.up i)
              (𝓝 b) (𝓝 (χ zC)) := by
            have h2 : ContinuousAt (fun yv => Θ.symm yv ∘ fun i => ULift.up i) b :=
              continuousAt_pi.mpr (fun i =>
                (continuous_apply (ULift.up i)).continuousAt.comp h1cont)
            have hval : (Θ.symm b ∘ fun i => ULift.up i) = χ zC := by
              rw [hΘsymmb]
              funext i
              rfl
            have h2' : Filter.Tendsto (fun yv => Θ.symm yv ∘ fun i => ULift.up i)
                (𝓝 b) (𝓝 (Θ.symm b ∘ fun i => ULift.up i)) := h2
            rwa [hval] at h2'
          exact htend.eventually (χ.open_target.mem_nhds (χ.map_source hzCsrc))
        have e5 : ∀ᶠ yv in 𝓝 b, Θ (χu (wOf yv)) = ξu (wOf yv) :=
          hwOf_tendsto.eventually hΘχ
        filter_upwards [e1, e2, e3, e5] with yv hy1 hy2 hy3 hy5
        have hχu : χu (wOf yv) = Θ.symm yv := by
          funext l
          obtain ⟨i⟩ := l
          show χ (χ.symm (Θ.symm yv ∘ fun i => ULift.up i)) i = Θ.symm yv ⟨i⟩
          rw [χ.right_inv hy3]
          rfl
        calc ξu (wOf yv) = Θ (χu (wOf yv)) := hy5.symm
          _ = Θ (Θ.symm yv) := by rw [hχu]
          _ = yv := Θ.right_inv hy1
      have hzero : ∀ᶠ w in 𝓝 zC, ftilde (pt (ξu w)) = 0 := by
        have e1 : ∀ᶠ w in 𝓝 zC, w.underlying ∈ V := by
          have h1 : Point.overOpen V ∈ 𝓝 zC := (Point.isOpen_overOpen V).mem_nhds hyV'
          filter_upwards [h1] with w hw
          exact hw
        have e2 : ∀ᶠ w in 𝓝 zC, x w ∈ Ψ.source :=
          hxcontAt.eventually (Ψ.open_source.mem_nhds (by rw [hx_z]; exact haΨsrc))
        have e3 : ∀ᶠ w in 𝓝 zC, x w ∈ U₀ :=
          hxcontAt.eventually (U₀.isOpen.mem_nhds (hx_z.symm ▸ haU₀))
        have hptΨ : ∀ᶠ w in 𝓝 zC, pt (ξu w) = Ψ (x w) := by
          filter_upwards [e1, e2] with w hwV hxsrc
          funext i
          by_cases hi : i ∈ Set.range P.map
          · obtain ⟨j, rfl⟩ := hi
            show (if h : P.map j ∈ Set.range P.map then (Ψ a) (P.map j)
              else ξu w (η.symm ⟨P.map j, h⟩)) = (Ψ (x w)) (P.map j)
            rw [dif_pos (Set.mem_range_self j), hΨdep a haΨsrc j, hrel j,
              hΨdep (x w) hxsrc j, ← hevalGen w hwV (P.relation j),
              P.aeval_val_relation j]
            simp [Point.evaluate, dif_pos hwV]
          · show (if h : i ∈ Set.range P.map then (Ψ a) i
              else ξu w (η.symm ⟨i, h⟩)) = (Ψ (x w)) i
            rw [dif_neg hi, hΨfree (x w) hxsrc i hi]
            show x w ((η (η.symm ⟨i, hi⟩)).1) = x w i
            rw [Equiv.apply_symm_apply]
        filter_upwards [hptΨ, e3, e1, e2, hsec0, W0.isOpen.mem_nhds hzW0]
          with w hpt hxU hwV hxsrc hsecw hwW0
        rw [hpt]
        show ffun (Ψ.symm (Ψ (x w))) = 0
        rw [Ψ.left_inv hxsrc]
        show (if h : x w ∈ U₀ then OkaRing.evalHom h f else 0) = 0
        split
        · obtain ⟨hxU', hgg⟩ := hgsec w hwW0
          rw [← hgg]
          exact hsecw hwW0
        · exact absurd hxU (by assumption)
      have hcomp0 : ∀ᶠ yv in 𝓝 b, ftilde (pt (ξu (wOf yv))) = 0 :=
        hwOf_tendsto.eventually hzero
      filter_upwards [hcomp0, hξwOf] with yv hy1 hy2
      rw [← hy2]
      exact hy1
    have hslice' : ∀ᶠ v in 𝓝 (Ψ a), (∀ j, v (P.map j) = (Ψ a) (P.map j)) → ftilde v = 0 := by
      have htend : Filter.Tendsto ξ' (𝓝 (Ψ a)) (𝓝 b) := by
        have hc : ContinuousAt ξ' (Ψ a) :=
          continuousAt_pi.mpr (fun l =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ)
              ((η l).1)).continuous.continuousAt)
        have hval : ξ' (Ψ a) = b := by
          funext l
          show (Ψ a) ((η l).1) = ξu zC l
          rw [hΨfree a haΨsrc ((η l).1) (η l).2]
          exact (congrFun hx_z ((η l).1)).symm
        have hc2 : Filter.Tendsto ξ' (𝓝 (Ψ a)) (𝓝 (ξ' (Ψ a))) := hc
        rwa [hval] at hc2
      have h1 : ∀ᶠ v in 𝓝 (Ψ a), ftilde (pt (ξ' v)) = 0 := htend.eventually hslice
      filter_upwards [h1] with v hv hdepv
      have hvpt : v = pt (ξ' v) := by
        funext i
        by_cases hi : i ∈ Set.range P.map
        · obtain ⟨j, rfl⟩ := hi
          show v (P.map j) = (if h : P.map j ∈ Set.range P.map then (Ψ a) (P.map j)
            else ξ' v (η.symm ⟨P.map j, h⟩))
          rw [dif_pos (Set.mem_range_self j)]
          exact hdepv j
        · show v i = (if h : i ∈ Set.range P.map then (Ψ a) i
            else ξ' v (η.symm ⟨i, h⟩))
          rw [dif_neg hi]
          show v i = v ((η (η.symm ⟨i, hi⟩)).1)
          rw [Equiv.apply_symm_apply]
      rw [hvpt]
      exact hv
    obtain ⟨Gfun, hGfun_an, hGfun_eq⟩ := hdivgen Finset.univ ftilde hftildean
      (by filter_upwards [hslice'] with v hv hv'; exact hv fun j => hv' j (Finset.mem_univ j))
    have hexists : ∃ (Wbig : Opens (ULift.{0} (Fin n) → ℂ)) (haW : a ∈ Wbig)
        (S : Fin k → OkaRing Wbig),
        ∀ j, ∀ᶠ t in 𝓝 a, ∀ h : t ∈ Wbig,
          OkaRing.evalHom h (S j) = Gfun j (Ψ t) := by
      obtain ⟨tΨ, htΨP, htΨopen, haΨ⟩ := mem_nhds_iff.mp hΨan.eventually_analyticAt
      set WΨ : Opens (ULift.{0} (Fin n) → ℂ) := ⟨tΨ, htΨopen⟩ with hWΨdef
      have hΨanOn : ∀ t ∈ WΨ, AnalyticAt ℂ (Ψ : (ULift.{0} (Fin n) → ℂ) →
          (ULift.{0} (Fin n) → ℂ)) t := fun t ht => htΨP ht
      have hexj : ∀ j, ∃ (Wj : Opens (ULift.{0} (Fin n) → ℂ)), Ψ a ∈ Wj ∧
          ∀ v ∈ Wj, AnalyticAt ℂ (Gfun j) v := by
        intro j
        obtain ⟨tj, htjP, htjopen, hatj⟩ :=
          mem_nhds_iff.mp (hGfun_an j).eventually_analyticAt
        exact ⟨⟨tj, htjopen⟩, hatj, fun v hv => htjP hv⟩
      choose WjOf hWj1 hWj2 using hexj
      refine ⟨⟨{t | t ∈ Ψ.source ∧ t ∈ U₀ ∧ t ∈ WΨ ∧ ∀ j, Ψ t ∈ WjOf j}, ?_⟩,
        ⟨haΨsrc, haU₀, haΨ, fun j => hWj1 j⟩,
        fun j => OkaRing.mk (fun t => Gfun j (Ψ t.1)) ?_, ?_⟩
      · rw [isOpen_iff_mem_nhds]
        intro t ht
        have htW : t ∈ WΨ := ht.2.2.1
        have hpre : ∀ᶠ u in 𝓝 t, ∀ j, Ψ u ∈ WjOf j :=
          (Filter.eventually_all).mpr (fun j =>
            (hΨanOn t htW).continuousAt.eventually ((WjOf j).isOpen.mem_nhds (ht.2.2.2 j)))
        filter_upwards [Ψ.open_source.mem_nhds ht.1, U₀.isOpen.mem_nhds ht.2.1,
          WΨ.isOpen.mem_nhds htW, hpre] with u hu1 hu2 hu3 hu4
        exact ⟨hu1, hu2, hu3, hu4⟩
      · refine AnalyticOn.congr (f := fun t => Gfun j (Ψ t)) ?_ ?_
        · intro t ht
          exact ((hWj2 j (Ψ t) (ht.2.2.2 j)).comp (hΨanOn t ht.2.2.1)).analyticWithinAt
        · intro t ht
          exact Subtype.val_injective.extend_apply (fun t => Gfun j (Ψ t.1)) 0 ⟨t, ht⟩
      · intro j
        exact Filter.Eventually.of_forall fun t h => rfl
    obtain ⟨Wbig, haW, S, hS⟩ := hexists
    refine ⟨fun j => (complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW (S j), ?_⟩
    rw [← hfF]
    have hFsum : (complexSpace (ULift.{0} (Fin n))).presheaf.germ U₀ a haU₀ f
        = ∑ j, ComplexAnalytic.germOfMvPolynomial a (P.relation j) *
            (complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW (S j) := by
      have hvaleq : ∀ᶠ t in 𝓝 a, ∀ (h1 : t ∈ U₀) (h2 : t ∈ Wbig),
          OkaRing.evalHom h1 f = OkaRing.evalHom h2
            (∑ j, (OkaRing.ofMvPolynomial Wbig (P.relation j) : OkaRing Wbig) * S j) := by
        have e1 : ∀ᶠ t in 𝓝 a, ftilde (Ψ t) =
            ∑ j, ((Ψ t) (P.map j) - (Ψ a) (P.map j)) • Gfun j (Ψ t) :=
          Filter.Tendsto.eventually hΨan.continuousAt hGfun_eq
        have e2 : ∀ᶠ t in 𝓝 a, t ∈ Ψ.source := Ψ.open_source.mem_nhds haΨsrc
        have e3 : ∀ᶠ t in 𝓝 a, ∀ j, ∀ h : t ∈ Wbig,
            OkaRing.evalHom h (S j) = Gfun j (Ψ t) :=
          (Filter.eventually_all).mpr hS
        filter_upwards [e1, e2, e3] with t ht1 ht2 ht3 h1 h2
        have hresj : ∀ j, OkaRing.evalHom h2
            (OkaRing.ofMvPolynomial Wbig (P.relation j)) =
            MvPolynomial.eval t (P.relation j) :=
          fun j => OkaRing.evalHom_ofMvPolynomial _ _ _
        calc OkaRing.evalHom h1 f = ffun t := by
              show OkaRing.evalHom h1 f =
                (if h : t ∈ U₀ then OkaRing.evalHom h f else 0)
              split
              · rfl
              · contradiction
          _ = ftilde (Ψ t) := by
              show ffun t = ffun (Ψ.symm (Ψ t))
              rw [Ψ.left_inv ht2]
          _ = ∑ j, ((Ψ t) (P.map j) - (Ψ a) (P.map j)) • Gfun j (Ψ t) := ht1
          _ = ∑ j, MvPolynomial.eval t (P.relation j) * Gfun j (Ψ t) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hΨdep t ht2 j, hΨdep a haΨsrc j, hrel j, smul_eq_mul, sub_zero]
          _ = OkaRing.evalHom h2
              (∑ j, (OkaRing.ofMvPolynomial Wbig (P.relation j)) * S j) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [map_mul, ht3 j h2, hresj j]
      have hgermeq : (complexSpace (ULift.{0} (Fin n))).presheaf.germ U₀ a haU₀ f =
          (complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW
            (∑ j, (OkaRing.ofMvPolynomial Wbig (P.relation j) : OkaRing Wbig) * S j) :=
        hgermcongrC f _ hvaleq
      rw [hgermeq]
      show ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom
          (∑ j, (OkaRing.ofMvPolynomial Wbig (P.relation j)) * S j) = _
      have hsum : ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom
            (∑ j, (OkaRing.ofMvPolynomial Wbig (P.relation j)) * S j)
          = ∑ j, ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom
              ((OkaRing.ofMvPolynomial Wbig (P.relation j)) * S j) :=
        map_sum _ _ _
      rw [hsum]
      apply Finset.sum_congr rfl
      intro j _
      have hmul : ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom
            ((OkaRing.ofMvPolynomial Wbig (P.relation j)) * S j)
          = ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom
              (OkaRing.ofMvPolynomial Wbig (P.relation j)) *
            ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom (S j) :=
        map_mul _ _ _
      rw [hmul]
      congr 1
      calc ((complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW).hom
            (OkaRing.ofMvPolynomial Wbig (P.relation j))
          = (complexSpace (ULift.{0} (Fin n))).presheaf.germ Wbig a haW
              (OkaRing.ofMvPolynomial Wbig (P.relation j)) := rfl
        _ = (complexSpace (ULift.{0} (Fin n))).presheaf.germ ⊤ a trivial
              (OkaRing.ofMvPolynomial ⊤ (P.relation j)) :=
            hgermcongrC _ _ (Filter.Eventually.of_forall fun t h1 h2 =>
              (OkaRing.evalHom_ofMvPolynomial _ h1 (P.relation j)).trans
                (OkaRing.evalHom_ofMvPolynomial _ h2 (P.relation j)).symm)
        _ = ComplexAnalytic.germOfMvPolynomial a (P.relation j) := rfl
    exact hFsum
  -- Surjectivity of `ε'`, via the chart pullback `φ` and the transition `Θ`.
  have hεsurj : ∀ h : (complexPointLocallyRingedSpace Y m).presheaf.stalk z, ∃ F, ε' F = h := by
    intro h
    obtain ⟨Fg, hFg⟩ := hφsurj h
    obtain ⟨U₁, hU₁, f₁, hf₁⟩ := (complexSpace (ULift.{0} (Fin m))).presheaf.exists_germ_eq Fg
    have hU₁' : χu zC ∈ U₁ := hU₁
    obtain ⟨Wφ, hzWφ, gφ, -, hWφUex, hgφeq⟩ := hφgerm U₁ hU₁' f₁
    obtain ⟨hWφU, hgφval⟩ := hWφUex
    have hφFg : φ Fg = (complexPointLocallyRingedSpace Y m).presheaf.germ Wφ zC hzWφ gφ := by
      rw [← hf₁]; exact hgφeq
    have hexists2 : ∃ (U₂ : Opens (ULift.{0} (Fin m) → ℂ)) (hbU₂ : b ∈ U₂) (f₂ : OkaRing U₂),
        ∀ᶠ yv in 𝓝 b, ∀ hΘ : Θ.symm yv ∈ U₁, ∀ h : yv ∈ U₂,
          OkaRing.evalHom h f₂ = OkaRing.evalHom hΘ f₁ := by
      have hΘsymman' : AnalyticAt ℂ (Θ.symm : (ULift.{0} (Fin m) → ℂ) →
          (ULift.{0} (Fin m) → ℂ)) b := by
        rw [← hΘb]; exact hΘsymman
      obtain ⟨tΘ, htΘP, htΘopen, hbΘ⟩ := mem_nhds_iff.mp hΘsymman'.eventually_analyticAt
      set WΘ : Opens (ULift.{0} (Fin m) → ℂ) := ⟨tΘ, htΘopen⟩ with hWΘdef
      have hΘanOn : ∀ yv ∈ WΘ, AnalyticAt ℂ (Θ.symm : (ULift.{0} (Fin m) → ℂ) →
          (ULift.{0} (Fin m) → ℂ)) yv := fun yv hyv => htΘP hyv
      have hbU1 : Θ.symm b ∈ U₁ := by
        rw [← hΘb, Θ.left_inv hΘsrc]; exact hU₁'
      set sfun : {yv : ULift.{0} (Fin m) → ℂ //
          yv ∈ Θ.target ∧ Θ.symm yv ∈ U₁ ∧ yv ∈ WΘ} → ℂ :=
        fun yv => OkaRing.evalHom (show Θ.symm yv.1 ∈ U₁ from yv.2.2.1) f₁ with hsfundef
      refine ⟨⟨{yv | yv ∈ Θ.target ∧ Θ.symm yv ∈ U₁ ∧ yv ∈ WΘ}, ?_⟩,
        ⟨hbΘtgt, hbU1, hbΘ⟩,
        OkaRing.mk sfun ?_, ?_⟩
      · rw [isOpen_iff_mem_nhds]
        intro yv hyv
        have hpre : ∀ᶠ u in 𝓝 yv, Θ.symm u ∈ U₁ :=
          (hΘanOn yv hyv.2.2).continuousAt.eventually (U₁.isOpen.mem_nhds hyv.2.1)
        filter_upwards [Θ.open_target.mem_nhds hyv.1, WΘ.isOpen.mem_nhds hyv.2.2, hpre]
          with u hu1 hu2 hu3
        exact ⟨hu1, hu3, hu2⟩
      · refine AnalyticOn.congr
          (f := fun yv => (fun t => if h : t ∈ U₁ then OkaRing.evalHom h f₁ else 0) (Θ.symm yv))
          ?_ ?_
        · intro yv hyv
          exact ((hOkaAn U₁ f₁ hyv.2.1).comp (hΘanOn yv hyv.2.2)).analyticWithinAt
        · intro yv hyv
          show Function.extend Subtype.val sfun 0 yv =
            (if h : Θ.symm yv ∈ U₁ then OkaRing.evalHom h f₁ else 0)
          calc Function.extend Subtype.val sfun 0 yv
              = OkaRing.evalHom hyv.2.1 f₁ :=
                Subtype.val_injective.extend_apply sfun 0 ⟨yv, hyv⟩
            _ = (if h : Θ.symm yv ∈ U₁ then OkaRing.evalHom h f₁ else 0) := by
                split
                · rfl
                · exact absurd hyv.2.1 (by assumption)
      · exact Filter.Eventually.of_forall fun yv hΘ h => rfl
    obtain ⟨U₂, hbU₂, f₂, hf₂⟩ := hexists2
    have hξ'cont : Continuous ξ' := continuous_pi fun l => continuous_apply _
    set U₃ : Opens (ULift.{0} (Fin n) → ℂ) :=
      ⟨ξ' ⁻¹' U₂.carrier, U₂.isOpen.preimage hξ'cont⟩ with hU₃def
    have hξ'a : ξ' a = b := by
      funext l
      show a (η l) = ξu zC l
      rw [hξudef]
      exact (congrFun hx_z (η l)).symm
    have haU₃ : a ∈ U₃ := by
      show ξ' a ∈ U₂.carrier
      rw [hξ'a]; exact hbU₂
    have hexists3 : ∃ (Fsec : OkaRing U₃), ∀ᶠ t in 𝓝 a, ∀ h : t ∈ U₃,
        OkaRing.evalHom h Fsec = OkaRing.evalHom (show ξ' t ∈ U₂ from h) f₂ := by
      have hξ'an : ∀ t, AnalyticAt ℂ ξ' t := fun t =>
        analyticAt_pi_iff.mpr (fun l =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ)
            ((η l).1)).analyticAt t)
      set sfun3 : U₃ → ℂ :=
        fun t => OkaRing.evalHom (show ξ' t.1 ∈ U₂ from t.2) f₂ with hsfun3def
      refine ⟨OkaRing.mk sfun3 ?_, ?_⟩
      · refine AnalyticOn.congr
          (f := fun t => (fun yv => if h : yv ∈ U₂ then OkaRing.evalHom h f₂ else 0) (ξ' t))
          ?_ ?_
        · intro t ht
          exact ((hOkaAn U₂ f₂ ht).comp (hξ'an t)).analyticWithinAt
        · intro t ht
          show Function.extend Subtype.val sfun3 0 t =
            (if h : ξ' t ∈ U₂ then OkaRing.evalHom h f₂ else 0)
          calc Function.extend Subtype.val sfun3 0 t
              = OkaRing.evalHom (show ξ' t ∈ U₂ from ht) f₂ :=
                Subtype.val_injective.extend_apply sfun3 0 ⟨t, ht⟩
            _ = (if h : ξ' t ∈ U₂ then OkaRing.evalHom h f₂ else 0) := by
                split
                · rfl
                · exact absurd ht (by assumption)
      · exact Filter.Eventually.of_forall fun t h => rfl
    obtain ⟨Fsec, hFsec⟩ := hexists3
    refine ⟨(complexSpace (ULift.{0} (Fin n))).presheaf.germ U₃ a haU₃ Fsec, ?_⟩
    obtain ⟨Wε, hzWε, gε, hgεval, hε'eq⟩ := hε'formula U₃ haU₃ Fsec
    rw [hε'eq, ← hFg, hφFg]
    apply hgermcongr
    have hxtend : Filter.Tendsto x (𝓝 zC) (𝓝 a) := by
      rw [← hx_z]; exact hxcontAt
    have hξutend : Filter.Tendsto ξu (𝓝 zC) (𝓝 b) := by
      have hc : ContinuousAt ξu zC := hξ'cont.continuousAt.comp hxcontAt
      rw [hbdef]
      exact hc
    have e1 : ∀ᶠ w in 𝓝 zC, ∀ h : x w ∈ U₃,
        OkaRing.evalHom h Fsec = OkaRing.evalHom (show ξ' (x w) ∈ U₂ from h) f₂ :=
      hxtend.eventually hFsec
    have e2 : ∀ᶠ w in 𝓝 zC, ∀ hΘ : Θ.symm (ξu w) ∈ U₁, ∀ h : ξu w ∈ U₂,
        OkaRing.evalHom h f₂ = OkaRing.evalHom hΘ f₁ :=
      hξutend.eventually hf₂
    filter_upwards [e1, e2, hΘχsymm, Wφ.isOpen.mem_nhds hzWφ] with w hw1 hw2 hw3 hw4 h1 h2
    obtain ⟨hxU3, hε1⟩ := hgεval w h1
    have hΘ : Θ.symm (ξu w) ∈ U₁ := hw3.symm ▸ hWφU w hw4
    calc gε ⟨w, h1⟩ = OkaRing.evalHom hxU3 Fsec := hε1
      _ = OkaRing.evalHom (show ξ' (x w) ∈ U₂ from hxU3) f₂ := hw1 hxU3
      _ = OkaRing.evalHom hΘ f₁ := hw2 hΘ _
      _ = OkaRing.evalHom (hWφU w h2) f₁ := by
          have hcong : ∀ {t1 t2 : ULift.{0} (Fin m) → ℂ} (h : t1 = t2) (h1 : t1 ∈ U₁)
              (h2 : t2 ∈ U₁), OkaRing.evalHom h1 f₁ = OkaRing.evalHom h2 f₁ := by
            intro t1 t2 h h1 h2; subst h; rfl
          exact hcong hw3 _ _
      _ = gφ ⟨w, h2⟩ := (hgφval ⟨w, h2⟩).symm
  -- Bijectivity of `β'`, then transport back to `q.stalkMap z`.
  have hβ'bij : Function.Bijective β' := by
    constructor
    · intro s1 s2 hs
      obtain ⟨Fb, hFb⟩ := ComplexAnalytic.surjective_stalkMap_analytificationIncl g' yG (s1 - s2)
      set F : (complexSpace (ULift.{0} (Fin n))).presheaf.stalk a := E0.symm Fb with hFdef
      have hFbE : Fb = E0 F := (E0.apply_symm_apply Fb).symm
      have hεF : ε' F = 0 := by
        have h1 : ε' F = β' (s1 - s2) := by
          show β' (((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom (E0 F)) = _
          rw [← hFbE, hFb]
        rw [h1, map_sub, hs, sub_self]
      obtain ⟨G, hG⟩ := hεinj F hεF
      have hE0germ : ∀ p : MvPolynomial (ULift.{0} (Fin n)) ℂ,
          E0 (ComplexAnalytic.germOfMvPolynomial a p) =
            ComplexAnalytic.germOfMvPolynomial (ComplexAnalytic.basePt g' yG) p := by
        intro p
        have hcast : ∀ {t1 t2 : ULift.{0} (Fin n) → ℂ} (h : t1 = t2)
            (s : (complexSpace (ULift.{0} (Fin n))).presheaf.obj (op ⊤)),
            RingEquiv.cast (R := fun t => ↥((complexSpace (ULift.{0} (Fin n))).presheaf.stalk t))
                h.symm
                ((complexSpace (ULift.{0} (Fin n))).presheaf.germ ⊤ t2 trivial s) =
              (complexSpace (ULift.{0} (Fin n))).presheaf.germ ⊤ t1 trivial s := by
          intro t1 t2 h s; subst h; rfl
        show RingEquiv.cast (R := fun t => ↥((complexSpace (ULift.{0} (Fin n))).presheaf.stalk t))
            (hinclbase.trans hbpz).symm
            ((complexSpace (ULift.{0} (Fin n))).presheaf.germ ⊤ a trivial
              ((okaGlobalOfMvPolynomial (ULift.{0} (Fin n))).hom p)) =
          (complexSpace (ULift.{0} (Fin n))).presheaf.germ ⊤ (ComplexAnalytic.basePt g' yG)
            trivial ((okaGlobalOfMvPolynomial (ULift.{0} (Fin n))).hom p)
        exact hcast (hinclbase.trans hbpz) _
      have hFbin : Fb ∈ ComplexAnalytic.analytificationGermIdeal g' yG := by
        rw [hFbE, hG, ComplexAnalytic.analytificationGermIdeal_eq_span, map_sum]
        apply Ideal.sum_mem
        intro j _
        rw [map_mul, hE0germ]
        have hmem : ComplexAnalytic.germOfMvPolynomial (ComplexAnalytic.basePt g' yG) (g' j) ∈
            Ideal.span (Set.range fun i =>
              ComplexAnalytic.germOfMvPolynomial (ComplexAnalytic.basePt g' yG) (g' i)) :=
          Ideal.subset_span ⟨j, rfl⟩
        have hmul := Ideal.mul_mem_left _ (E0 (G j)) hmem
        rw [mul_comm (E0 (G j))
          (ComplexAnalytic.germOfMvPolynomial (ComplexAnalytic.basePt g' yG) (g' j))] at hmul
        exact hmul
      have hmk : Ideal.Quotient.mk (ComplexAnalytic.analytificationGermIdeal g' yG) Fb = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hFbin
      have h0 : ((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom Fb = 0 := by
        rw [← ComplexAnalytic.germQuotEquivStalk_mk g' yG Fb, hmk, map_zero]
      rw [hFb] at h0
      exact sub_eq_zero.mp h0
    · intro h
      obtain ⟨F, hF⟩ := hεsurj h
      refine ⟨((ComplexAnalytic.analytificationIncl g').stalkMap yG).hom (E0 F), ?_⟩
      exact hF
  have hqeq : ∀ s, (q.stalkMap z).hom s = β' (E1.symm (E2 s)) := by
    intro s
    simp [hβ'def]
  have hfun : (q.stalkMap z).hom = β' ∘ ⇑E1.symm ∘ ⇑E2 := funext hqeq
  rw [hfun]
  exact hβ'bij.comp ((EquivLike.bijective E1.symm).comp (EquivLike.bijective E2))


/-- Bijectivity of the comparison stalk map, given a pointed submersive local presentation of
`Y` at `z`, a Psi local biholomorphism at the corresponding point preserving free coordinates,
and surjectivity of the pullback along the local complex chart onto the holomorphic stalk. -/
@[blueprint "comparison_stalk_bijective_from_psi_and_chart"]
theorem comparisonStalkBijectiveFromPsiAndChart
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom)
    (e : (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace.toTopCat
      ≃ₜ ComplexPoint Y)
    (q : complexPointLocallyRingedSpace Y m ⟶
      (ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace)
    (hqbase : q.base = (TopCat.isoOfHomeo e).inv)
    (hcomp : q ≫ ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex Y hLFT) =
      complexPointEvaluationHom Y m)
    (z : complexPointLocallyRingedSpace Y m)
    (V : Y.left.Opens) (hVaff : IsAffineOpen V) (hyV : (z : ComplexPoint Y).underlying ∈ V)
    {n k : ℕ}
    (P : Algebra.SubmersivePresentation ℂ Γ(Y.left, V) (ULift.{0} (Fin n)) (Fin k))
    (hdim : n = m + k)
    (a : ULift.{0} (Fin n) → ℂ)
    (ha : ∀ i, a i = Point.evaluate V (P.val i) (z : ComplexPoint Y))
    (hrel : ∀ j, MvPolynomial.eval a (P.relation j) = 0)
    (hdet : (Matrix.of fun i j =>
        MvPolynomial.eval a (MvPolynomial.pderiv (P.map i) (P.relation j))).det ≠ 0)
    (hpsi : ∃ Ψ : OpenPartialHomeomorph (ULift.{0} (Fin n) → ℂ) (ULift.{0} (Fin n) → ℂ),
      a ∈ Ψ.source ∧
        (∀ x ∈ Ψ.source, ∀ j, (Ψ x) (P.map j) = MvPolynomial.eval x (P.relation j)) ∧
        (∀ x ∈ Ψ.source, ∀ i ∉ Set.range P.map, (Ψ x) i = x i) ∧
        AnalyticAt ℂ (Ψ : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ)) a ∧
        AnalyticAt ℂ (Ψ.symm : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ)) (Ψ a))
    (hsurjChart :
      let χ := ComplexPoint.localChart Y m (z : ComplexPoint Y)
      let χu : ComplexPoint Y → ULift.{0} (Fin m) → ℂ := fun w i => χ w i.down
      ∃ (φ : (complexSpace (ULift.{0} (Fin m))).presheaf.stalk (χu z) →+*
          (complexPointLocallyRingedSpace Y m).presheaf.stalk z),
        (∀ (U : Opens (ULift.{0} (Fin m) → ℂ)) (hU : χu z ∈ U) (f : OkaRing U),
          ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : (z : ComplexPoint Y) ∈ W)
            (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
            (∀ w ∈ W, w ∈ χ.source) ∧
            (∃ (hWU : ∀ w ∈ W, χu w ∈ U),
              ∀ w : W, g w = OkaRing.evalHom (hWU w.1 w.2) f) ∧
            φ ((complexSpace (ULift.{0} (Fin m))).presheaf.germ U (χu z) hU f) =
              (complexPointLocallyRingedSpace Y m).presheaf.germ W z hzW g) ∧
        Function.Surjective φ) :
    Function.Bijective (q.stalkMap z).hom :=
  comparisonStalkBijectiveFromPsiAndChartProof Y m hLFT e q hqbase hcomp z V hVaff hyV P hdim a
    ha hrel hdet hpsi hsurjChart

end HodgeAtoms
