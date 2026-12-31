module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Topologies.PullbackCoverGlueing
import StacksFrontier.AlgebraicGeometry.ModuleLimits.RestrictGlue
import StacksFrontier.AlgebraicGeometry.ModuleLimits.CanonicalRestriction
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.present_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.affine_lci_test_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.thetaPullback_iso_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.local_data_source_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.local_data_source_transport.api
import Hironaka.Scheme.Modules.AffineLocal
public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

set_option maxRecDepth 8192

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The affine normalized comparison on `Spec L` attached to one compatible affine
local datum, as in the test in `IsNormalizedLCIChartComparison`. -/
private noncomputable def chartComparisonAffineThetaOfDatum
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact (Scheme.Modules.pullback z.V.source).obj
          ((Scheme.Modules.pullback r).obj Line[A]) ≅
        (Scheme.Modules.pullback z.V.source).obj Line[B] := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  let hId : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source =
      z.V.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of z.L)) ≫ z.V.source = z.V.source
    simp
  have hUT : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source =
      z.T.source ≫ (z.s ≫ r) := by rw [← Category.assoc, z.hv, z.hr_source]
  exact ((Scheme.Modules.pullbackCongr z.hr_source).app Line[A] ≪≫
      ((Scheme.Modules.pullbackComp z.V.source r).app Line[A]).symm).symm ≪≫
    affCompTheta z.U z.T (z.s ≫ r) hUT z.liftU ≪≫
      (affCompTheta z.V z.T z.s (hId.trans z.hv.symm) z.liftV).symm ≪≫
      (Scheme.Modules.pullbackCongr hId).app Line[B]

/-- `ThetaOfDatum` is the ratio of the two affine comparisons into the common chart. -/
private theorem thetaOfDatum_eq_affCompTheta
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      have hId : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source =
          z.V.source := by
        rw [Algebra.algebraMap_self]
        change Spec.map (𝟙 (CommRingCat.of z.L)) ≫ z.V.source = z.V.source
        simp
      have hUT : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source =
          z.T.source ≫ (z.s ≫ r) := by rw [← Category.assoc, z.hv, z.hr_source]
      exact chartComparisonAffineThetaOfDatum r hr z =
        ((Scheme.Modules.pullbackCongr z.hr_source).app Line[A] ≪≫
            ((Scheme.Modules.pullbackComp z.V.source r).app Line[A]).symm).symm ≪≫
          affCompTheta z.U z.T (z.s ≫ r) hUT z.liftU ≪≫
          (affCompTheta z.V z.T z.s (hId.trans z.hv.symm) z.liftV).symm ≪≫
          (Scheme.Modules.pullbackCongr hId).app Line[B] := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  rfl

/-- The affine normalized comparison of one datum, transported from `Spec L` to the
open `opensRange` of its source map in the target chart. -/
noncomputable def chartComparisonAffinePhiOfDatum
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact ((Scheme.Modules.pullback r).obj Line[A]).over z.V.source.opensRange ≅
        (Line[B]).over z.V.source.opensRange := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  let U : B.W.Opens := z.V.source.opensRange
  let M : B.W.Modules := (Scheme.Modules.pullback r).obj Line[A]
  let N : B.W.Modules := Line[B]
  let e := z.V.source.isoOpensRange
  let hι : e.inv ≫ z.V.source = U.ι := Scheme.Hom.isoOpensRange_inv_comp z.V.source
  let Θι : (Scheme.Modules.pullback U.ι).obj M ≅ (Scheme.Modules.pullback U.ι).obj N :=
    ((Scheme.Modules.pullbackCongr hι).app M).symm ≪≫
    ((Scheme.Modules.pullbackComp e.inv z.V.source).app M).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso (chartComparisonAffineThetaOfDatum r hr z) ≪≫
    (Scheme.Modules.pullbackComp e.inv z.V.source).app N ≪≫
    (Scheme.Modules.pullbackCongr hι).app N
  let ηι := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let Θrestrict : (Scheme.Modules.restrictFunctor U.ι).obj M ≅
      (Scheme.Modules.restrictFunctor U.ι).obj N :=
    (ηι.app M) ≪≫ Θι ≪≫ (ηι.app N).symm
  let overIsoM : (Scheme.Modules.overEquiv U).inverse.obj
        ((Scheme.Modules.restrictFunctor U.ι).obj M) ≅ M.over U :=
    (Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app _).symm
  let overIsoN : (Scheme.Modules.overEquiv U).inverse.obj
        ((Scheme.Modules.restrictFunctor U.ι).obj N) ≅ N.over U :=
    (Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app N).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app _).symm
  exact overIsoM.symm ≪≫ (Scheme.Modules.overEquiv U).inverse.mapIso Θrestrict ≪≫ overIsoN

/-- The factorisation of `fromSpec` of an affine open `V'` inside the source range
through the source map of a datum. -/
private noncomputable def chartComparisonFactorSpecMap
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV' : IsAffineOpen V') (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec (B.W.presheaf.obj (op V')) ⟶ Spec (CommRingCat.of z.L) := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  let U : B.W.Opens := z.V.source.opensRange
  have hpre : hV'.fromSpec ⁻¹ᵁ U = ⊤ := by
    ext ξ
    constructor
    · intro _
      trivial
    · intro _
      have hξ : hV'.fromSpec.base ξ ∈ V' := by
        have hmem : hV'.fromSpec.base ξ ∈ hV'.fromSpec.opensRange := ⟨ξ, rfl⟩
        rwa [hV'.opensRange_fromSpec] at hmem
      exact hV'le hξ
  let eRange : Set.range ⇑(⊤ : (Spec (B.W.presheaf.obj (op V'))).Opens).ι =
      Set.range ⇑(hV'.fromSpec ⁻¹ᵁ U).ι := by
    rw [hpre]
  exact (Spec (B.W.presheaf.obj (op V'))).topIso.inv ≫
    (IsOpenImmersion.isoOfRangeEq _ _ eRange).hom ≫
    (hV'.fromSpec ∣_ U) ≫ z.V.source.isoOpensRange.inv

/-- The factorisation map composed with the source map is `fromSpec`. -/
private theorem chartComparisonFactorSpecMap_comp
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV' : IsAffineOpen V') (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact chartComparisonFactorSpecMap r hr z hV' hV'le ≫ z.V.source =
        hV'.fromSpec := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  let U : B.W.Opens := z.V.source.opensRange
  have hpre : hV'.fromSpec ⁻¹ᵁ U = ⊤ := by
    ext ξ
    constructor
    · intro _
      trivial
    · intro _
      have hξ : hV'.fromSpec.base ξ ∈ V' := by
        have hmem : hV'.fromSpec.base ξ ∈ hV'.fromSpec.opensRange := ⟨ξ, rfl⟩
        rwa [hV'.opensRange_fromSpec] at hmem
      exact hV'le hξ
  unfold chartComparisonFactorSpecMap
  simp only [Category.assoc]
  rw [Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι]
  have htop : ((Spec (B.W.presheaf.obj (op V'))).topIso.inv ≫
        (IsOpenImmersion.isoOfRangeEq (⊤ : (Spec (B.W.presheaf.obj (op V'))).Opens).ι
          (hV'.fromSpec ⁻¹ᵁ U).ι (by rw [hpre])).hom) ≫
        (hV'.fromSpec ⁻¹ᵁ U).ι = 𝟙 _ := by
    rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, ← Scheme.topIso_hom,
      Iso.inv_hom_id]
  rw [← Category.assoc ((Spec (B.W.presheaf.obj (op V'))).topIso.inv)
      (IsOpenImmersion.isoOfRangeEq (⊤ : (Spec (B.W.presheaf.obj (op V'))).Opens).ι
        (hV'.fromSpec ⁻¹ᵁ U).ι (by rw [hpre])).hom
      ((hV'.fromSpec ⁻¹ᵁ U).ι ≫ hV'.fromSpec),
    ← Category.assoc _ (hV'.fromSpec ⁻¹ᵁ U).ι hV'.fromSpec, htop, Category.id_comp]

/-- A common affine refinement package for two affine data over an affine open
`V'` inside both source ranges, as needed for `affCompTheta_baseChange` and
`affCompTheta_comp`. -/
private structure CommonRefinementData
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x₁ x₂ : B.W}
    (z₁ : ChartComparisonAffineLocalData A B r hr x₁)
    (z₂ : ChartComparisonAffineLocalData A B r hr x₂)
    {V' : B.W.Opens} (hV' : IsAffineOpen V')
    (hle₁ : by
      letI := z₁.commRingR
      letI := z₁.commRingK
      letI := z₁.commRingL
      letI := z₁.algebraRK
      letI := z₁.algebraRL
      letI := z₁.algebraKL
      letI := z₁.scalarTower
      letI := z₁.etaleKL
      letI := z₁.baseOpen
      letI := z₁.V_sourceOpen
      letI := z₁.etaleS
      exact V' ≤ z₁.V.source.opensRange)
    (hle₂ : by
      letI := z₂.commRingR
      letI := z₂.commRingK
      letI := z₂.commRingL
      letI := z₂.algebraRK
      letI := z₂.algebraRL
      letI := z₂.algebraKL
      letI := z₂.scalarTower
      letI := z₂.etaleKL
      letI := z₂.baseOpen
      letI := z₂.V_sourceOpen
      letI := z₂.etaleS
      exact V' ≤ z₂.V.source.opensRange) where
  Rstar : Type u
  [commRingRstar : CommRing Rstar]
  Kstar : Type u
  [commRingKstar : CommRing Kstar]
  [algebraRstarKstar : Algebra Rstar Kstar]
  [algebraRstarLstar : Algebra Rstar Γ(B.W, V')]
  [algebraKstarLstar : Algebra Kstar Γ(B.W, V')]
  [scalarTowerStar : IsScalarTower Rstar Kstar Γ(B.W, V')]
  [etaleStar : Algebra.Etale Kstar Γ(B.W, V')]
  [algebraZ1R : @Algebra z₁.R Rstar z₁.commRingR.toCommSemiring commRingRstar.toRing.toSemiring]
  [algebraZ1K : @Algebra z₁.K Kstar z₁.commRingK.toCommSemiring commRingKstar.toRing.toSemiring]
  [algebraZ1L : @Algebra z₁.L Γ(B.W, V') z₁.commRingL.toCommSemiring inferInstance]
  [algebraZ1RKstar : @Algebra z₁.R Kstar z₁.commRingR.toCommSemiring commRingKstar.toRing.toSemiring]
  [algebraZ1RLstar : @Algebra z₁.R Γ(B.W, V') z₁.commRingR.toCommSemiring inferInstance]
  [scalarTowerZ1K : IsScalarTower z₁.R Rstar Kstar]
  [scalarTowerZ1L : IsScalarTower z₁.R Rstar Γ(B.W, V')]
  [algebraZ2R : @Algebra z₂.R Rstar z₂.commRingR.toCommSemiring commRingRstar.toRing.toSemiring]
  [algebraZ2K : @Algebra z₂.K Kstar z₂.commRingK.toCommSemiring commRingKstar.toRing.toSemiring]
  [algebraZ2L : @Algebra z₂.L Γ(B.W, V') z₂.commRingL.toCommSemiring inferInstance]
  [algebraZ2RKstar : @Algebra z₂.R Kstar z₂.commRingR.toCommSemiring commRingKstar.toRing.toSemiring]
  [algebraZ2RLstar : @Algebra z₂.R Γ(B.W, V') z₂.commRingR.toCommSemiring inferInstance]
  [scalarTowerZ2K : IsScalarTower z₂.R Rstar Kstar]
  [scalarTowerZ2L : IsScalarTower z₂.R Rstar Γ(B.W, V')]
  baseStar : Spec (CommRingCat.of Rstar) ⟶ S
  [baseStarOpen : IsOpenImmersion baseStar]
  Ustar : AffineLCIChartPresentation A (B := Kstar) baseStar
  Vstar : AffineLCIChartPresentation B (B := Γ(B.W, V')) baseStar
  Dstar : LCICurveChart f
  Tstar : AffineLCIChartPresentation Dstar (B := Γ(B.W, V')) baseStar
  sstar : Dstar.W ⟶ B.W
  [etaleSstar : Etale sstar]
  hsstar : sstar ≫ B.e = Dstar.e
  hvstar : Tstar.source ≫ sstar = Vstar.source
  hrstar : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
    Ustar.source = Vstar.source ≫ r
  liftUstar : Ustar.extension.Hom Tstar.extension
  liftVstar : Vstar.extension.Hom Tstar.extension
  hvB : Vstar.source = hV'.fromSpec
  T1star : AffineLCIChartPresentation z₁.D (B := Γ(B.W, V')) baseStar
  t₁ : Dstar.W ⟶ z₁.D.W
  [etaleT1 : Etale t₁]
  ht₁ : t₁ ≫ z₁.D.e = Dstar.e
  hvT1 : Tstar.source ≫ t₁ = T1star.source
  hvU1 : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
    Ustar.source = T1star.source ≫ (z₁.s ≫ r)
  hvV1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
      Vstar.source = T1star.source ≫ z₁.s
  hvT1' : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
      T1star.source = Tstar.source ≫ t₁
  liftU1star : Ustar.extension.Hom T1star.extension
  liftV1star : Vstar.extension.Hom T1star.extension
  liftT1star : T1star.extension.Hom Tstar.extension
  resU1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact z₁.U.extension.Hom Ustar.extension
  resT1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact z₁.T.extension.Hom T1star.extension
  resV1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact z₁.V.extension.Hom Vstar.extension
  hσR1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₁.R Rstar)) ≫ z₁.base = baseStar
  hσK1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₁.K Kstar)) ≫ z₁.U.source = Ustar.source
  hσL1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₁.L Γ(B.W, V'))) ≫ z₁.T.source = T1star.source
  hσVsrc1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₁.L Γ(B.W, V'))) ≫ z₁.V.source = Vstar.source
  hσUamb1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom resU1.toRingHom) ≫ z₁.U.ambient = Ustar.ambient
  hσTamb1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom resT1.toRingHom) ≫ z₁.T.ambient = T1star.ambient
  hσVamb1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom resV1.toRingHom) ≫ z₁.V.ambient = Vstar.ambient
  hKL1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact ∀ k : z₁.K, algebraMap z₁.L Γ(B.W, V') (algebraMap z₁.K z₁.L k) = algebraMap Kstar Γ(B.W, V') (algebraMap z₁.K Kstar k)
  hliftU1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact ∀ y : z₁.U.extension.Ring, resT1.toRingHom (z₁.liftU.toRingHom y) = liftU1star.toRingHom (resU1.toRingHom y)
  hliftV1 : by
        letI := z₁.commRingR
        letI := z₁.commRingK
        letI := z₁.commRingL
        letI := z₁.algebraRK
        letI := z₁.algebraRL
        letI := z₁.algebraKL
        letI := z₁.scalarTower
        letI := z₁.etaleKL
        letI := z₁.baseOpen
        letI := z₁.V_sourceOpen
        letI := z₁.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ1R
        letI := algebraZ1K
        letI := algebraZ1L
        letI := algebraZ1RKstar
        letI := algebraZ1RLstar
        letI := scalarTowerZ1K
        letI := scalarTowerZ1L
        letI := commRingRstar
        letI := commRingKstar
        exact ∀ y : z₁.V.extension.Ring, resT1.toRingHom (z₁.liftV.toRingHom y) = liftV1star.toRingHom (resV1.toRingHom y)
  T2star : AffineLCIChartPresentation z₂.D (B := Γ(B.W, V')) baseStar
  t₂ : Dstar.W ⟶ z₂.D.W
  [etaleT2 : Etale t₂]
  ht₂ : t₂ ≫ z₂.D.e = Dstar.e
  hvT2 : Tstar.source ≫ t₂ = T2star.source
  hvU2 : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
    Ustar.source = T2star.source ≫ (z₂.s ≫ r)
  hvV2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
      Vstar.source = T2star.source ≫ z₂.s
  hvT2' : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
      T2star.source = Tstar.source ≫ t₂
  liftU2star : Ustar.extension.Hom T2star.extension
  liftV2star : Vstar.extension.Hom T2star.extension
  liftT2star : T2star.extension.Hom Tstar.extension
  resU2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact z₂.U.extension.Hom Ustar.extension
  resT2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact z₂.T.extension.Hom T2star.extension
  resV2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact z₂.V.extension.Hom Vstar.extension
  hσR2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₂.R Rstar)) ≫ z₂.base = baseStar
  hσK2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₂.K Kstar)) ≫ z₂.U.source = Ustar.source
  hσL2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₂.L Γ(B.W, V'))) ≫ z₂.T.source = T2star.source
  hσVsrc2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom (algebraMap z₂.L Γ(B.W, V'))) ≫ z₂.V.source = Vstar.source
  hσUamb2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom resU2.toRingHom) ≫ z₂.U.ambient = Ustar.ambient
  hσTamb2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom resT2.toRingHom) ≫ z₂.T.ambient = T2star.ambient
  hσVamb2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact Spec.map (CommRingCat.ofHom resV2.toRingHom) ≫ z₂.V.ambient = Vstar.ambient
  hKL2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact ∀ k : z₂.K, algebraMap z₂.L Γ(B.W, V') (algebraMap z₂.K z₂.L k) = algebraMap Kstar Γ(B.W, V') (algebraMap z₂.K Kstar k)
  hliftU2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact ∀ y : z₂.U.extension.Ring, resT2.toRingHom (z₂.liftU.toRingHom y) = liftU2star.toRingHom (resU2.toRingHom y)
  hliftV2 : by
        letI := z₂.commRingR
        letI := z₂.commRingK
        letI := z₂.commRingL
        letI := z₂.algebraRK
        letI := z₂.algebraRL
        letI := z₂.algebraKL
        letI := z₂.scalarTower
        letI := z₂.etaleKL
        letI := z₂.baseOpen
        letI := z₂.V_sourceOpen
        letI := z₂.etaleS
        letI := algebraRstarKstar
        letI := algebraRstarLstar
        letI := algebraKstarLstar
        letI := scalarTowerStar
        letI := etaleStar
        letI := algebraZ2R
        letI := algebraZ2K
        letI := algebraZ2L
        letI := algebraZ2RKstar
        letI := algebraZ2RLstar
        letI := scalarTowerZ2K
        letI := scalarTowerZ2L
        letI := commRingRstar
        letI := commRingKstar
        exact ∀ y : z₂.V.extension.Ring, resT2.toRingHom (z₂.liftV.toRingHom y) = liftV2star.toRingHom (resV2.toRingHom y)

open TensorProduct in
/-- If `P₀` is standard smooth of relative dimension `d` over `R₀`, `Rstar` is a localization of
`R₀` away from `s₀`, and `Pstar` is a localization of `P₀` away from `k₀` compatibly as an
`Rstar`-algebra, then `Pstar` is standard smooth of relative dimension `d` over `Rstar`. -/
private theorem isStandardSmoothOfRelativeDimension_localization_baseChange
    {R₀ Rstar P₀ Pstar : Type u}
    [CommRing R₀] [CommRing Rstar] [CommRing P₀] [CommRing Pstar]
    [Algebra R₀ Rstar] [Algebra R₀ P₀] [Algebra R₀ Pstar]
    [Algebra Rstar Pstar] [Algebra P₀ Pstar]
    [IsScalarTower R₀ Rstar Pstar] [IsScalarTower R₀ P₀ Pstar]
    (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d R₀ P₀]
    (s₀ : R₀) [IsLocalization.Away s₀ Rstar]
    (k₀ : P₀) [IsLocalization.Away k₀ Pstar] :
    Algebra.IsStandardSmoothOfRelativeDimension d Rstar Pstar := by
  let φ₀ : Rstar ⊗[R₀] P₀ →ₐ[R₀] Pstar :=
    Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom R₀ Rstar Pstar)
      (IsScalarTower.toAlgHom R₀ P₀ Pstar)
      (fun _ _ => Commute.all _ _)
  let : Algebra (Rstar ⊗[R₀] P₀) Pstar := φ₀.toRingHom.toAlgebra
  have : IsScalarTower Rstar (Rstar ⊗[R₀] P₀) Pstar :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap Rstar Pstar r = φ₀ (r ⊗ₜ[R₀] (1 : P₀))
      simp [φ₀]
  have hpow : ∀ m : ℕ, ((1 : Rstar) ⊗ₜ[R₀] k₀) ^ m = (1 : Rstar) ⊗ₜ[R₀] (k₀ ^ m) := by
    intro m
    induction m with
    | zero => simp [Algebra.TensorProduct.one_def]
    | succ m ih =>
      rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_succ]
  have hloc : IsLocalization.Away ((1 : Rstar) ⊗ₜ[R₀] k₀) Pstar := by
    refine IsLocalization.Away.mk _ ?_ ?_ ?_
    · change IsUnit (φ₀ ((1 : Rstar) ⊗ₜ[R₀] k₀))
      simp only [φ₀, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
        IsScalarTower.toAlgHom_apply]
      exact IsLocalization.Away.algebraMap_isUnit k₀
    · intro z
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers k₀) z
      refine ⟨n, (1 : Rstar) ⊗ₜ[R₀] a, ?_⟩
      change z * (φ₀ ((1 : Rstar) ⊗ₜ[R₀] k₀)) ^ n = φ₀ ((1 : Rstar) ⊗ₜ[R₀] a)
      rw [← map_pow, hpow]
      simpa [φ₀] using hz
    · intro x y hxy
      have hclear : ∀ w : Rstar ⊗[R₀] P₀,
          ∃ (m : ℕ) (a : P₀), (algebraMap R₀ Rstar (s₀ ^ m) ⊗ₜ[R₀] (1 : P₀)) * w =
            (1 : Rstar) ⊗ₜ[R₀] a := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul r p =>
          obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers s₀) r
          refine ⟨m, b • p, ?_⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm (algebraMap R₀ Rstar (s₀ ^ m)) r,
            hr, one_mul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        | add w₁ w₂ h₁ h₂ =>
          obtain ⟨m₁, a₁, hm₁⟩ := h₁
          obtain ⟨m₂, a₂, hm₂⟩ := h₂
          refine ⟨m₁ + m₂, s₀ ^ m₂ • a₁ + s₀ ^ m₁ • a₂, ?_⟩
          rw [mul_add, TensorProduct.tmul_add]
          congr 1
          · rw [pow_add, map_mul,
              show (algebraMap R₀ Rstar (s₀ ^ m₁) * algebraMap R₀ Rstar (s₀ ^ m₂)) ⊗ₜ[R₀] (1 : P₀) =
                (algebraMap R₀ Rstar (s₀ ^ m₂) ⊗ₜ[R₀] (1 : P₀)) *
                (algebraMap R₀ Rstar (s₀ ^ m₁) ⊗ₜ[R₀] (1 : P₀)) by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]]
            rw [mul_assoc, hm₁, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
          · rw [pow_add, map_mul,
              show (algebraMap R₀ Rstar (s₀ ^ m₁) * algebraMap R₀ Rstar (s₀ ^ m₂)) ⊗ₜ[R₀] (1 : P₀) =
                (algebraMap R₀ Rstar (s₀ ^ m₁) ⊗ₜ[R₀] (1 : P₀)) *
                (algebraMap R₀ Rstar (s₀ ^ m₂) ⊗ₜ[R₀] (1 : P₀)) by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]]
            rw [mul_assoc, hm₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      obtain ⟨m, a, hma⟩ := hclear (x - y)
      have ha0 : algebraMap P₀ Pstar a = 0 := by
        have h1 : φ₀ ((algebraMap R₀ Rstar (s₀ ^ m) ⊗ₜ[R₀] (1 : P₀)) * (x - y)) =
            φ₀ ((1 : Rstar) ⊗ₜ[R₀] a) := congrArg φ₀ hma
        have hxy0 : φ₀ (x - y) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hxy
        rw [map_mul, hxy0, mul_zero] at h1
        simpa [φ₀] using h1.symm
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers k₀) Pstar a).mp ha0
      refine ⟨n, ?_⟩
      apply sub_eq_zero.mp
      rw [← mul_sub]
      have hu : IsUnit (algebraMap R₀ Rstar (s₀ ^ m)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit s₀).pow m
      obtain ⟨u, hu_eq⟩ := hu
      have hu_tmul : (u.inv ⊗ₜ[R₀] (1 : P₀)) * (algebraMap R₀ Rstar (s₀ ^ m) ⊗ₜ[R₀] (1 : P₀)) = 1 := by
        have hinv : (u.inv : Rstar) * algebraMap R₀ Rstar (s₀ ^ m) = 1 := by
          have hunit : ((u⁻¹ : Rstarˣ) : Rstar) * ((u : Rstarˣ) : Rstar) = 1 :=
            Units.inv_mul u
          rw [← hu_eq]
          exact hunit
        have ht : ((u.inv : Rstar) * algebraMap R₀ Rstar (s₀ ^ m)) ⊗ₜ[R₀] (1 : P₀) =
            (1 : Rstar) ⊗ₜ[R₀] (1 : P₀) :=
          congrArg (fun r : Rstar => r ⊗ₜ[R₀] (1 : P₀)) hinv
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht, ← Algebra.TensorProduct.one_def]
      calc ((1 : Rstar) ⊗ₜ[R₀] k₀) ^ n * (x - y)
          = ((u.inv ⊗ₜ[R₀] (1 : P₀)) * (algebraMap R₀ Rstar (s₀ ^ m) ⊗ₜ[R₀] (1 : P₀))) *
              (((1 : Rstar) ⊗ₜ[R₀] k₀) ^ n * (x - y)) := by rw [hu_tmul, one_mul]
        _ = (u.inv ⊗ₜ[R₀] (1 : P₀)) *
              (((1 : Rstar) ⊗ₜ[R₀] k₀) ^ n *
                ((algebraMap R₀ Rstar (s₀ ^ m) ⊗ₜ[R₀] (1 : P₀)) * (x - y))) := by ring
        _ = (u.inv ⊗ₜ[R₀] (1 : P₀)) * (((1 : Rstar) ⊗ₜ[R₀] (k₀ ^ n)) * ((1 : Rstar) ⊗ₜ[R₀] a)) := by
            rw [hma, hpow n]
        _ = (u.inv ⊗ₜ[R₀] (1 : P₀)) * ((1 : Rstar) ⊗ₜ[R₀] (k₀ ^ n * a)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = 0 := by rw [hn, TensorProduct.tmul_zero, mul_zero]
  have : IsLocalization.Away ((1 : Rstar) ⊗ₜ[R₀] k₀) Pstar := hloc
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Rstar ⊗[R₀] P₀) Pstar :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away ((1 : Rstar) ⊗ₜ[R₀] k₀)
  have h := Algebra.IsStandardSmoothOfRelativeDimension.trans
    (n := d) (m := 0) (R := Rstar) (S := Rstar ⊗[R₀] P₀) (T := Pstar)
  simpa using h

/-- Given an open subset `O` and two affine opens `U₁`, `U₂` of a scheme `X`, any point in
`O ⊓ U₁ ⊓ U₂` lies in an open subset contained in `O` that is simultaneously a basic open of
`U₁` and a basic open of `U₂`. -/
private theorem exists_commonBasicOpen_of_two
    {X : Scheme.{u}} {O U₁ U₂ : X.Opens}
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    {x : X} (hxO : x ∈ O) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) :
    ∃ (f₁ : Γ(X, U₁)) (f₂ : Γ(X, U₂)),
      X.basicOpen f₁ = X.basicOpen f₂ ∧ X.basicOpen f₁ ≤ O ∧ x ∈ X.basicOpen f₁ := by
  obtain ⟨a₁, ha₁_le, hxa₁⟩ := hU₁.exists_basicOpen_le (V := O ⊓ U₂) ⟨x, ⟨hxO, hx₂⟩⟩ hx₁
  obtain ⟨g₁, g₂, hEq, hxg⟩ :=
    exists_basicOpen_le_affine_inter (hU₁.basicOpen a₁) hU₂ x ⟨hxa₁, hx₂⟩
  obtain ⟨f₁, hf₁⟩ := hU₁.basicOpen_basicOpen_is_basicOpen a₁ g₁
  refine ⟨f₁, g₂, hf₁.trans hEq, ?_, hf₁.symm ▸ hxg⟩
  rw [hf₁]
  exact (X.basicOpen_le g₁).trans (fun _ hz => (ha₁_le hz).1)

/-- For an open immersion `g : Spec R ⟶ X`, there is a ring isomorphism `R ≃+* Γ(X, g.opensRange)`
whose `Spec.map` composed with `g` is the canonical `fromSpec` morphism of `g.opensRange`. -/
private theorem exists_ringEquiv_opensRange_specMap
    {X : Scheme.{u}} {R : Type u} [CommRing R]
    (g : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion g] :
    ∃ (e : R ≃+* Γ(X, g.opensRange)),
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ g = (isAffineOpen_opensRange g).fromSpec := by
  let hU : IsAffineOpen g.opensRange := isAffineOpen_opensRange g
  let isoG : Spec Γ(X, g.opensRange) ≅ Spec (CommRingCat.of R) :=
    hU.isoSpec.symm ≪≫ g.isoOpensRange.symm
  let φ : CommRingCat.of R ⟶ Γ(X, g.opensRange) := Spec.preimage isoG.hom
  let ψ : Γ(X, g.opensRange) ⟶ CommRingCat.of R := Spec.preimage isoG.inv
  have hφψ : φ ≫ ψ = 𝟙 (CommRingCat.of R) := by
    rw [← Spec.preimage_comp, isoG.inv_hom_id, Spec.preimage_id]
  have hψφ : ψ ≫ φ = 𝟙 Γ(X, g.opensRange) := by
    rw [← Spec.preimage_comp, isoG.hom_inv_id, Spec.preimage_id]
  let eCat : CommRingCat.of R ≅ Γ(X, g.opensRange) := ⟨φ, ψ, hφψ, hψφ⟩
  let e : R ≃+* Γ(X, g.opensRange) := eCat.commRingCatIsoToRingEquiv
  refine ⟨e, ?_⟩
  have hSpec : Spec.map (CommRingCat.ofHom e.toRingHom) = isoG.hom := by
    have h1 : CommRingCat.ofHom e.toRingHom = φ := rfl
    rw [h1]
    exact Spec.map_preimage isoG.hom
  rw [hSpec]
  simp only [isoG, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Scheme.Hom.isoOpensRange_inv_comp]
  rfl

/-- Construct an `AffineLCIChartPresentation` of an `LCICurveChart` from compatible affine opens
`W_S ⊆ S` and `W_E ⊆ E.P` with `W_E ≤ E.p ⁻¹ᵁ W_S`. The extension ring is concretely
`Γ(E.P, W_E)`, witnessed by the identity ring equivalence. -/
private theorem exists_affineLCIChartPresentation_of_opens
    {S C : Scheme.{u}} {f : C ⟶ S} (E : LCICurveChart f)
    {W_S : S.Opens} (hWS : IsAffineOpen W_S)
    {W_E : E.P.Opens} (hWE : IsAffineOpen W_E)
    (hWE_le_S : W_E ≤ E.p ⁻¹ᵁ W_S)
    [IsClosedImmersion E.i]
    [Algebra Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E)]
    (hEW_overBase : (hWE.preimage E.i).fromSpec ≫ E.e ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫ hWS.fromSpec) :
    ∃ (Estar : AffineLCIChartPresentation E (B := Γ(E.W, E.i ⁻¹ᵁ W_E)) hWS.fromSpec),
      (∃ e : Γ(E.P, W_E) ≃+* Estar.extension.Ring,
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWE.fromSpec = Estar.ambient) ∧
      Estar.source = (hWE.preimage E.i).fromSpec := by
  let : SmoothOfRelativeDimension E.d E.p := E.smooth
  let : IsOpenImmersion hWS.fromSpec := hWS.isOpenImmersion_fromSpec
  let : IsOpenImmersion hWE.fromSpec := hWE.isOpenImmersion_fromSpec
  let hEW : IsAffineOpen (E.i ⁻¹ᵁ W_E) := hWE.preimage E.i
  let : IsOpenImmersion hEW.fromSpec := hEW.isOpenImmersion_fromSpec
  let P_E := Γ(E.P, W_E)
  let : Algebra Γ(S, W_S) P_E := (E.p.appLE W_S W_E hWE_le_S).hom.toAlgebra
  have hWE_overBase : hWE.fromSpec ≫ E.p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) P_E)) ≫ hWS.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec E.p hWS hWE hWE_le_S).symm
  have hsm_Spec : SmoothOfRelativeDimension E.d
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) P_E))) := by
    have hsm_ep : SmoothOfRelativeDimension E.d (hWE.fromSpec ≫ E.p) := by
      have h := (inferInstance : SmoothOfRelativeDimension (0 + E.d) (hWE.fromSpec ≫ E.p))
      simpa using h
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) P_E))) (𝟙 _)
        hWS.fromSpec (hWE.fromSpec ≫ E.p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) hWS.fromSpec (hWE.fromSpec ≫ E.p)
        (by rw [Category.id_comp, hWE_overBase]) ?_
      rw [hWE_overBase, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange,
        Scheme.Hom.preimage_top]
      ext q
      simp [Scheme.Hom.opensRange]
    exact MorphismProperty.of_isPullback hpb.flip hsm_ep
  have hsmPE : Algebra.Smooth Γ(S, W_S) P_E := by
    have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) P_E))) :=
      SmoothOfRelativeDimension.smooth E.d _
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance)
  have hEi_sq : hEW.fromSpec ≫ E.i =
      Spec.map (CommRingCat.ofHom (E.i.app W_E).hom) ≫ hWE.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec E.i hWE hEW le_rfl).symm
    simpa [Scheme.Hom.app_eq_appLE] using h1
  have hπ_comm : ∀ a : Γ(S, W_S),
      (E.i.app W_E).hom (algebraMap Γ(S, W_S) P_E a) = algebraMap Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E) a := by
    intro a
    have hSpec : Spec.map (CommRingCat.ofHom ((E.i.app W_E).hom.comp (algebraMap Γ(S, W_S) P_E))) ≫
          hWS.fromSpec =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫ hWS.fromSpec := by
      calc Spec.map (CommRingCat.ofHom ((E.i.app W_E).hom.comp (algebraMap Γ(S, W_S) P_E))) ≫ hWS.fromSpec
          = Spec.map (CommRingCat.ofHom (E.i.app W_E).hom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) P_E)) ≫ hWS.fromSpec := by
              rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (E.i.app W_E).hom) ≫ hWE.fromSpec ≫ E.p := by
              rw [← hWE_overBase]
        _ = hEW.fromSpec ≫ E.i ≫ E.p := by rw [← Category.assoc, ← hEi_sq, Category.assoc]
        _ = hEW.fromSpec ≫ E.e ≫ f := by rw [E.comm]
        _ = Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫ hWS.fromSpec :=
              hEW_overBase
    have hHom := Spec.map_injective ((cancel_mono hWS.fromSpec).mp hSpec)
    exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) a
  let π_alg : P_E →ₐ[Γ(S, W_S)] Γ(E.W, E.i ⁻¹ᵁ W_E) :=
    { toRingHom := (E.i.app W_E).hom, commutes' := hπ_comm }
  have hπ_surj : Function.Surjective π_alg := E.i.app_surjective W_E hWE
  refine ⟨{
    extension := Algebra.Extension.ofSurjective π_alg hπ_surj
    smooth := hsmPE
    ambient := hWE.fromSpec
    ambientOpen := hWE.isOpenImmersion_fromSpec
    source := hEW.fromSpec
    sourceOpen := hEW.isOpenImmersion_fromSpec
    overBase := hWE_overBase
    cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom (E.i.app W_E).hom))
      hEW.fromSpec hWE.fromSpec E.i hEi_sq
      (by rw [hWE.opensRange_fromSpec, hEW.opensRange_fromSpec])).flip }, ⟨RingEquiv.refl _, ?_⟩, rfl⟩
  have h1 : CommRingCat.ofHom (RingEquiv.refl Γ(E.P, W_E)).toRingHom = 𝟙 Γ(E.P, W_E) := by
    rw [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id]
    rfl
  calc Spec.map (CommRingCat.ofHom (RingEquiv.refl Γ(E.P, W_E)).toRingHom) ≫ hWE.fromSpec
      = Spec.map (𝟙 Γ(E.P, W_E)) ≫ hWE.fromSpec := by rw [h1]
    _ = hWE.fromSpec := by rw [Spec.map_id, Category.id_comp]

/-- Restrict an existing `AffineLCIChartPresentation` `P₀` of an `LCICurveChart` to a refined
presentation `Estar` whose ambient open `W_E` is a basic open inside `P₀.ambient.opensRange`.
Adapted from the draft in `common_refinement_helpers.lean` (agy-1213-lfm9), with the ambient
comparison stated through a ring equivalence as in
`exists_affineLCIChartPresentation_of_opens`. -/
private theorem exists_extensionHom_of_basicOpen
    {S C : Scheme.{u}} {f : C ⟶ S} (E : LCICurveChart f)
    {R₀ B₀ : Type u} [CommRing R₀] [CommRing B₀] [Algebra R₀ B₀]
    {base₀ : Spec (CommRingCat.of R₀) ⟶ S} [IsOpenImmersion base₀]
    (P₀ : AffineLCIChartPresentation E (B := B₀) base₀)
    [IsOpenImmersion P₀.ambient]
    {W_S : S.Opens} (hWS : IsAffineOpen W_S)
    {W_E : E.P.Opens} (hWE : IsAffineOpen W_E)
    [Algebra Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E)]
    [Algebra R₀ Γ(S, W_S)]
    (hσR : Spec.map (CommRingCat.ofHom (algebraMap R₀ Γ(S, W_S))) ≫ base₀ = hWS.fromSpec)
    (Estar : AffineLCIChartPresentation E (B := Γ(E.W, E.i ⁻¹ᵁ W_E)) hWS.fromSpec)
    [IsClosedImmersion E.i]
    (hEstar_src : Estar.source = (hWE.preimage E.i).fromSpec)
    (hEstar_amb : ∃ e : Γ(E.P, W_E) ≃+* Estar.extension.Ring,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWE.fromSpec = Estar.ambient)
    (hWE_basic : ∃ (g₀ : P₀.extension.Ring)
      (e₀ : P₀.extension.Ring ≃+* Γ(E.P, P₀.ambient.opensRange)),
      Spec.map (CommRingCat.ofHom e₀.toRingHom) ≫ P₀.ambient =
        (isAffineOpen_opensRange P₀.ambient).fromSpec ∧
      W_E = E.P.basicOpen (e₀ g₀)) :
    ∃ (algB : Algebra B₀ Γ(E.W, E.i ⁻¹ᵁ W_E))
      (algR : Algebra R₀ Γ(E.W, E.i ⁻¹ᵁ W_E))
      (tower : by
        letI := algR
        exact IsScalarTower R₀ Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E)),
      by
        letI := algB
        letI := algR
        letI := tower
        exact ∃ (res : P₀.extension.Hom Estar.extension),
          (∃ g₀ : P₀.extension.Ring,
            @IsLocalization.Away P₀.extension.Ring _ g₀ Estar.extension.Ring _
              res.toRingHom.toAlgebra) ∧
          Spec.map (CommRingCat.ofHom (algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫
            P₀.source = Estar.source ∧
          Spec.map (CommRingCat.ofHom res.toRingHom) ≫ P₀.ambient = Estar.ambient := by
  -- Adapted from the draft proof in `common_refinement_helpers.lean` (agy-1213-lfm9),
  -- with `e_amb` taken from `hEstar_amb` instead of an ill-typed equality of ambient maps.
  letI : IsOpenImmersion P₀.source := P₀.sourceOpen
  letI : IsOpenImmersion Estar.ambient := Estar.ambientOpen
  letI : IsOpenImmersion Estar.source := Estar.sourceOpen
  letI : IsOpenImmersion hWS.fromSpec := hWS.isOpenImmersion_fromSpec
  letI : IsOpenImmersion hWE.fromSpec := hWE.isOpenImmersion_fromSpec
  obtain ⟨e_amb, he_amb_spec⟩ := hEstar_amb
  obtain ⟨g₀, e₀, he₀, hWE_eq⟩ := hWE_basic
  let hEW : IsAffineOpen (E.i ⁻¹ᵁ W_E) := hWE.preimage E.i
  let U_E : E.P.Opens := P₀.ambient.opensRange
  let hUE : IsAffineOpen U_E := isAffineOpen_opensRange P₀.ambient
  have hWE_le_UE : W_E ≤ U_E := by
    rw [hWE_eq]
    exact E.P.basicOpen_le (e₀ g₀)
  let res_ring : P₀.extension.Ring →+* Estar.extension.Ring :=
    e_amb.toRingHom.comp ((E.P.presheaf.map (homOfLE hWE_le_UE).op).hom.comp e₀.toRingHom)
  have hSpec_res : Spec.map (CommRingCat.ofHom res_ring) ≫ P₀.ambient = Estar.ambient := by
    calc Spec.map (CommRingCat.ofHom res_ring) ≫ P₀.ambient
        = Spec.map (CommRingCat.ofHom e_amb.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (E.P.presheaf.map (homOfLE hWE_le_UE).op).hom) ≫
            Spec.map (CommRingCat.ofHom e₀.toRingHom) ≫ P₀.ambient := by
            have hdef : res_ring =
                e_amb.toRingHom.comp
                  ((E.P.presheaf.map (homOfLE hWE_le_UE).op).hom.comp e₀.toRingHom) := rfl
            rw [hdef]
            simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom e_amb.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (E.P.presheaf.map (homOfLE hWE_le_UE).op).hom) ≫
            hUE.fromSpec := by rw [he₀]
      _ = Spec.map (CommRingCat.ofHom e_amb.toRingHom) ≫ hWE.fromSpec := by
            have h2 : Spec.map (CommRingCat.ofHom (E.P.presheaf.map (homOfLE hWE_le_UE).op).hom) ≫
                hUE.fromSpec = hWE.fromSpec :=
              IsAffineOpen.map_fromSpec hUE hWE (homOfLE hWE_le_UE).op
            rw [h2]
      _ = Estar.ambient := he_amb_spec
  have hLoc : @IsLocalization.Away P₀.extension.Ring _ g₀ Estar.extension.Ring _
      res_ring.toAlgebra := by
    letI : Algebra P₀.extension.Ring Estar.extension.Ring := res_ring.toAlgebra
    letI : Algebra Γ(E.P, U_E) Γ(E.P, W_E) :=
      (E.P.presheaf.map (homOfLE hWE_le_UE).op).hom.toAlgebra
    haveI hloc_UE : IsLocalization.Away (e₀ g₀) Γ(E.P, W_E) := by
      subst hWE_eq
      exact hUE.isLocalization_basicOpen (e₀ g₀)
    refine IsLocalization.Away.mk _ ?_ ?_ ?_
    · change IsUnit (e_amb ((E.P.presheaf.map (homOfLE hWE_le_UE).op).hom (e₀ g₀)))
      exact (IsLocalization.Away.algebraMap_isUnit (e₀ g₀)).map e_amb.toRingHom
    · intro z0
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
        IsLocalization.surj (Submonoid.powers (e₀ g₀)) (e_amb.symm z0)
      refine ⟨n, e₀.symm a, ?_⟩
      change z0 * (e_amb ((E.P.presheaf.map (homOfLE hWE_le_UE).op).hom (e₀ g₀))) ^ n =
        e_amb ((E.P.presheaf.map (homOfLE hWE_le_UE).op).hom (e₀ (e₀.symm a)))
      apply e_amb.symm.injective
      simp only [map_mul, map_pow, e_amb.symm_apply_apply, e₀.apply_symm_apply]
      rw [← map_pow]
      exact ha
    · intro x1 x2 hx
      have hx' : algebraMap Γ(E.P, U_E) Γ(E.P, W_E) (e₀ x1) =
          algebraMap Γ(E.P, U_E) Γ(E.P, W_E) (e₀ x2) := e_amb.injective hx
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers (e₀ g₀)) Γ(E.P, W_E)).mp hx'
      refine ⟨n, e₀.injective ?_⟩
      simpa only [map_mul, map_pow] using hn
  have hEW_le_src : E.i ⁻¹ᵁ W_E ≤ P₀.source.opensRange := by
    intro q hq
    have hqUE : E.i.base q ∈ P₀.ambient.opensRange := hWE_le_UE hq
    have hmem : q ∈ Set.range (CategoryTheory.Limits.pullback.fst E.i P₀.ambient) := by
      rw [Scheme.Pullback.range_fst]
      exact hqUE
    obtain ⟨u, hu⟩ := hmem
    refine ⟨P₀.cartesian.isoPullback.inv.base u, ?_⟩
    have hfac : P₀.cartesian.isoPullback.inv ≫ P₀.source =
        CategoryTheory.Limits.pullback.fst E.i P₀.ambient := by
      calc P₀.cartesian.isoPullback.inv ≫ P₀.source
          = P₀.cartesian.isoPullback.inv ≫ P₀.cartesian.isoPullback.hom ≫
              CategoryTheory.Limits.pullback.fst E.i P₀.ambient := by
              rw [P₀.cartesian.isoPullback_hom_fst]
        _ = CategoryTheory.Limits.pullback.fst E.i P₀.ambient := by
              rw [Iso.inv_hom_id_assoc]
    change (P₀.cartesian.isoPullback.inv ≫ P₀.source).base u = q
    rw [hfac, hu]
  obtain ⟨e_src, he_src⟩ := exists_ringEquiv_opensRange_specMap P₀.source
  let ρB_ring : B₀ →+* Γ(E.W, E.i ⁻¹ᵁ W_E) :=
    (E.W.presheaf.map (homOfLE hEW_le_src).op).hom.comp e_src.toRingHom
  letI : Algebra B₀ Γ(E.W, E.i ⁻¹ᵁ W_E) := ρB_ring.toAlgebra
  have hSpec_ρB : Spec.map (CommRingCat.ofHom (algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫
      P₀.source = Estar.source := by
    calc Spec.map (CommRingCat.ofHom ρB_ring) ≫ P₀.source
        = Spec.map (CommRingCat.ofHom (E.W.presheaf.map (homOfLE hEW_le_src).op).hom) ≫
            Spec.map (CommRingCat.ofHom e_src.toRingHom) ≫ P₀.source := by
            have hdef : ρB_ring =
                (E.W.presheaf.map (homOfLE hEW_le_src).op).hom.comp e_src.toRingHom := rfl
            rw [hdef]
            simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (E.W.presheaf.map (homOfLE hEW_le_src).op).hom) ≫
            (isAffineOpen_opensRange P₀.source).fromSpec := by rw [he_src]
      _ = hEW.fromSpec := by
            exact IsAffineOpen.map_fromSpec (isAffineOpen_opensRange P₀.source) hEW
              (homOfLE hEW_le_src).op
      _ = Estar.source := hEstar_src.symm
  letI : Algebra R₀ Γ(E.W, E.i ⁻¹ᵁ W_E) :=
    ((algebraMap Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E)).comp (algebraMap R₀ Γ(S, W_S))).toAlgebra
  have hTower : IsScalarTower R₀ Γ(S, W_S) Γ(E.W, E.i ⁻¹ᵁ W_E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hres_R : ∀ a : R₀,
      res_ring (algebraMap R₀ P₀.extension.Ring a) =
        algebraMap Γ(S, W_S) Estar.extension.Ring (algebraMap R₀ Γ(S, W_S) a) := by
    intro a
    have hSpec : Spec.map (CommRingCat.ofHom (res_ring.comp (algebraMap R₀ P₀.extension.Ring))) ≫
          base₀ =
        Spec.map (CommRingCat.ofHom
          ((algebraMap Γ(S, W_S) Estar.extension.Ring).comp (algebraMap R₀ Γ(S, W_S)))) ≫ base₀ := by
      calc Spec.map (CommRingCat.ofHom (res_ring.comp (algebraMap R₀ P₀.extension.Ring))) ≫ base₀
          = Spec.map (CommRingCat.ofHom res_ring) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R₀ P₀.extension.Ring)) ≫ base₀ := by
              simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom res_ring) ≫ P₀.ambient ≫ E.p := by rw [← P₀.overBase]
        _ = Estar.ambient ≫ E.p := by rw [← Category.assoc, hSpec_res]
        _ = Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Estar.extension.Ring)) ≫
              hWS.fromSpec := Estar.overBase
        _ = Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Estar.extension.Ring)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R₀ Γ(S, W_S))) ≫ base₀ :=
            congrArg (fun g : Spec Γ(S, W_S) ⟶ S =>
              Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Estar.extension.Ring)) ≫ g)
              hσR.symm
        _ = Spec.map (CommRingCat.ofHom
              ((algebraMap Γ(S, W_S) Estar.extension.Ring).comp (algebraMap R₀ Γ(S, W_S)))) ≫
              base₀ := by
              simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hHom := Spec.map_injective ((cancel_mono base₀).mp hSpec)
    exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) a
  have hres_alg : ∀ y : P₀.extension.Ring,
      algebraMap Estar.extension.Ring Γ(E.W, E.i ⁻¹ᵁ W_E) (res_ring y) =
        algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E) (algebraMap P₀.extension.Ring B₀ y) := by
    intro y
    have hSpec : Spec.map (CommRingCat.ofHom
          ((algebraMap Estar.extension.Ring Γ(E.W, E.i ⁻¹ᵁ W_E)).comp res_ring)) ≫ P₀.ambient =
        Spec.map (CommRingCat.ofHom
          ((algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E)).comp (algebraMap P₀.extension.Ring B₀))) ≫
          P₀.ambient := by
      calc Spec.map (CommRingCat.ofHom
              ((algebraMap Estar.extension.Ring Γ(E.W, E.i ⁻¹ᵁ W_E)).comp res_ring)) ≫ P₀.ambient
          = Spec.map (CommRingCat.ofHom (algebraMap Estar.extension.Ring Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫
              Spec.map (CommRingCat.ofHom res_ring) ≫ P₀.ambient := by
              simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap Estar.extension.Ring Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫
              Estar.ambient := by rw [hSpec_res]
        _ = Estar.source ≫ E.i := Estar.cartesian.w.symm
        _ = Spec.map (CommRingCat.ofHom (algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫
              P₀.source ≫ E.i := by rw [← hSpec_ρB, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P₀.extension.Ring B₀)) ≫ P₀.ambient := by
              rw [P₀.cartesian.w]
        _ = Spec.map (CommRingCat.ofHom
              ((algebraMap B₀ Γ(E.W, E.i ⁻¹ᵁ W_E)).comp (algebraMap P₀.extension.Ring B₀))) ≫
              P₀.ambient := by
              simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hHom := Spec.map_injective ((cancel_mono P₀.ambient).mp hSpec)
    exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) y
  let res : P₀.extension.Hom Estar.extension :=
    { toRingHom := res_ring
      toRingHom_algebraMap := hres_R
      algebraMap_toRingHom := hres_alg }
  exact ⟨inferInstance, inferInstance, hTower, res, ⟨g₀, hLoc⟩, hSpec_ρB, hSpec_res⟩

/-- Extend a lift of extension homs through a localization away from `g`, when the
target ring `R'` is itself a localization of `R` away from `s` and the image of `g` is a
unit. Adapted from the lift construction in `agy-1213-lfm9`'s
`common_refinement_helpers.lean` (diff lines 713-747). -/
private theorem exists_extensionHom_lift_of_localization
    {R K L R' K' L' : Type u}
    [CommRing R] [CommRing K] [CommRing L] [CommRing R'] [CommRing K'] [CommRing L']
    [Algebra R K] [Algebra R L] [Algebra K L]
    [Algebra R' K'] [Algebra R' L'] [Algebra K' L']
    [Algebra R R'] [Algebra K K'] [Algebra L L']
    (hKL : ∀ k : K, algebraMap L L' (algebraMap K L k) =
      algebraMap K' L' (algebraMap K K' k))
    {U : Algebra.Extension R K} {T : Algebra.Extension R L}
    {U' : Algebra.Extension R' K'} {T' : Algebra.Extension R' L'}
    (f : U.Hom T) (a : U.Hom U') (b : T.Hom T')
    (s : R) (g : U.Ring)
    [IsLocalization.Away s R']
    (hg : @IsLocalization.Away U.Ring _ g U'.Ring _ a.toRingHom.toAlgebra)
    (hgUnit : IsUnit (b.toRingHom (f.toRingHom g))) :
    ∃ f' : U'.Hom T', ∀ y : U.Ring,
      b.toRingHom (f.toRingHom y) = f'.toRingHom (a.toRingHom y) := by
  letI : Algebra U.Ring U'.Ring := a.toRingHom.toAlgebra
  haveI : IsLocalization.Away g U'.Ring := hg
  have halg : ∀ y : U.Ring, algebraMap U.Ring U'.Ring y = a.toRingHom y :=
    fun y => rfl
  let liftRing : U'.Ring →+* T'.Ring :=
    IsLocalization.Away.lift (g := b.toRingHom.comp f.toRingHom) g hgUnit
  have hlift : ∀ y : U.Ring, b.toRingHom (f.toRingHom y) = liftRing (a.toRingHom y) := by
    intro y
    rw [← halg y]
    exact (IsLocalization.Away.lift_eq (g := b.toRingHom.comp f.toRingHom) g hgUnit y).symm
  have hR : ∀ x : R', liftRing (algebraMap R' U'.Ring x) =
      algebraMap R' T'.Ring (algebraMap R' R' x) := by
    have hEq : liftRing.comp (algebraMap R' U'.Ring) = algebraMap R' T'.Ring := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      apply RingHom.ext
      intro r
      simp only [RingHom.comp_apply]
      rw [← a.toRingHom_algebraMap, ← hlift, f.toRingHom_algebraMap]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      exact b.toRingHom_algebraMap r
    intro x
    have hx := congrFun (congrArg DFunLike.coe hEq) x
    simpa using hx
  have hAlg : ∀ u : U'.Ring, algebraMap T'.Ring L' (liftRing u) =
      algebraMap K' L' (algebraMap U'.Ring K' u) := by
    have hEq : (algebraMap T'.Ring L').comp liftRing =
        (algebraMap K' L').comp (algebraMap U'.Ring K') := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      apply RingHom.ext
      intro y
      simp only [RingHom.comp_apply]
      rw [halg, ← hlift, b.algebraMap_toRingHom, f.algebraMap_toRingHom,
        a.algebraMap_toRingHom]
      exact hKL _
    intro u
    have hu := congrFun (congrArg DFunLike.coe hEq) u
    simpa using hu
  let fstar : U'.Hom T' :=
    { toRingHom := liftRing
      toRingHom_algebraMap := hR
      algebraMap_toRingHom := hAlg }
  exact ⟨fstar, hlift⟩

/-- Common principal neighbourhoods in the base and in the two ambient schemes for two affine
local comparison data, around the images of a point of their overlap. -/
private theorem exists_common_principal_neighbourhoods
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x₁ x₂ : B.W}
    (z₁ : ChartComparisonAffineLocalData A B r hr x₁)
    (z₂ : ChartComparisonAffineLocalData A B r hr x₂)
    {V' : B.W.Opens} (hV' : IsAffineOpen V')
    (hle₁ : by
      letI := z₁.commRingR
      letI := z₁.commRingK
      letI := z₁.commRingL
      letI := z₁.algebraRK
      letI := z₁.algebraRL
      letI := z₁.algebraKL
      letI := z₁.scalarTower
      letI := z₁.etaleKL
      letI := z₁.baseOpen
      letI := z₁.V_sourceOpen
      letI := z₁.etaleS
      exact V' ≤ z₁.V.source.opensRange)
    (hle₂ : by
      letI := z₂.commRingR
      letI := z₂.commRingK
      letI := z₂.commRingL
      letI := z₂.algebraRK
      letI := z₂.algebraRL
      letI := z₂.algebraKL
      letI := z₂.scalarTower
      letI := z₂.etaleKL
      letI := z₂.baseOpen
      letI := z₂.V_sourceOpen
      letI := z₂.etaleS
      exact V' ≤ z₂.V.source.opensRange)
    {y : B.W} (hy : y ∈ V') :
    by
      letI := z₁.commRingR
      letI := z₁.commRingK
      letI := z₁.commRingL
      letI := z₁.algebraRK
      letI := z₁.algebraRL
      letI := z₁.algebraKL
      letI := z₁.scalarTower
      letI := z₁.etaleKL
      letI := z₁.baseOpen
      letI := z₁.V_sourceOpen
      letI := z₁.etaleS
      letI := z₁.U.ambientOpen
      letI := z₁.V.ambientOpen
      letI := z₂.commRingR
      letI := z₂.commRingK
      letI := z₂.commRingL
      letI := z₂.algebraRK
      letI := z₂.algebraRL
      letI := z₂.algebraKL
      letI := z₂.scalarTower
      letI := z₂.etaleKL
      letI := z₂.baseOpen
      letI := z₂.V_sourceOpen
      letI := z₂.etaleS
      letI := z₂.U.ambientOpen
      letI := z₂.V.ambientOpen
      exact ∃ (W_S : S.Opens) (s₁ : Γ(S, z₁.base.opensRange)) (s₂ : Γ(S, z₂.base.opensRange))
        (W_A : A.P.Opens) (a₁ : Γ(A.P, z₁.U.ambient.opensRange))
        (a₂ : Γ(A.P, z₂.U.ambient.opensRange))
        (W_B : B.P.Opens) (b₁ : Γ(B.P, z₁.V.ambient.opensRange))
        (b₂ : Γ(B.P, z₂.V.ambient.opensRange)) (V'' : B.W.Opens),
        S.basicOpen s₁ = W_S ∧ S.basicOpen s₂ = W_S ∧
        A.P.basicOpen a₁ = W_A ∧ A.P.basicOpen a₂ = W_A ∧
        B.P.basicOpen b₁ = W_B ∧ B.P.basicOpen b₂ = W_B ∧
        (B.e ≫ f) y ∈ W_S ∧ (r ≫ A.i) y ∈ W_A ∧ B.i y ∈ W_B ∧
        y ∈ V'' ∧ V'' = B.i ⁻¹ᵁ W_B ∧
        W_A ≤ A.p ⁻¹ᵁ W_S ∧ W_B ≤ B.p ⁻¹ᵁ W_S ∧
        V'' ≤ V' ⊓ r ⁻¹ᵁ (A.i ⁻¹ᵁ W_A) := by
  letI : IsClosedImmersion B.i := B.regular.1
  have hBase {x : B.W} (z : ChartComparisonAffineLocalData A B r hr x) (hz : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact y ∈ z.V.source.opensRange) : by
      letI := z.commRingR
      letI := z.baseOpen
      exact (B.e ≫ f) y ∈ z.base.opensRange := by
    letI := z.commRingR
    letI := z.commRingK
    letI := z.commRingL
    letI := z.algebraRK
    letI := z.algebraRL
    letI := z.algebraKL
    letI := z.scalarTower
    letI := z.etaleKL
    letI := z.baseOpen
    letI := z.V_sourceOpen
    letI := z.etaleS
    obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.mp hz
    have hFactor : z.V.source ≫ B.e ≫ f =
        (Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap z.R z.V.extension.Ring))) ≫ z.base := by
      rw [← B.comm, ← Category.assoc, z.V.cartesian.w, Category.assoc,
        z.V.overBase, Category.assoc]
    refine Scheme.Hom.mem_opensRange.mpr ⟨
      (Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap z.R z.V.extension.Ring))) p, ?_⟩
    simpa only [Scheme.Hom.comp_apply, hp] using
      (congrArg (fun g : Spec (CommRingCat.of z.L) ⟶ S => g p) hFactor).symm
  have hAmbA {x : B.W} (z : ChartComparisonAffineLocalData A B r hr x) (hz : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      letI := z.U.ambientOpen
      exact y ∈ z.V.source.opensRange) : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      letI := z.U.ambientOpen
      exact (r ≫ A.i) y ∈ z.U.ambient.opensRange := by
    letI := z.commRingR
    letI := z.commRingK
    letI := z.commRingL
    letI := z.algebraRK
    letI := z.algebraRL
    letI := z.algebraKL
    letI := z.scalarTower
    letI := z.etaleKL
    letI := z.baseOpen
    letI := z.V_sourceOpen
    letI := z.etaleS
    letI := z.U.ambientOpen
    letI := z.U.sourceOpen
    obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.mp hz
    have h1 : z.U.source ((Spec.map (CommRingCat.ofHom (algebraMap z.K z.L))) p) = r y := by
      have h := congrArg (fun g : Spec (CommRingCat.of z.L) ⟶ A.W => g p) z.hr_source
      simpa only [Scheme.Hom.comp_apply, hp] using h
    refine Scheme.Hom.mem_opensRange.mpr ⟨
      (Spec.map (CommRingCat.ofHom (algebraMap z.U.extension.Ring z.K)))
        ((Spec.map (CommRingCat.ofHom (algebraMap z.K z.L))) p), ?_⟩
    have h := congrArg (fun g : Spec (CommRingCat.of z.K) ⟶ A.P =>
      g ((Spec.map (CommRingCat.ofHom (algebraMap z.K z.L))) p)) z.U.cartesian.w
    simpa only [Scheme.Hom.comp_apply, h1] using h.symm
  have hAmbB {x : B.W} (z : ChartComparisonAffineLocalData A B r hr x) (hz : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      letI := z.V.ambientOpen
      exact y ∈ z.V.source.opensRange) : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := z.V.ambientOpen
      exact B.i y ∈ z.V.ambient.opensRange := by
    letI := z.commRingR
    letI := z.commRingK
    letI := z.commRingL
    letI := z.algebraRK
    letI := z.algebraRL
    letI := z.algebraKL
    letI := z.scalarTower
    letI := z.etaleKL
    letI := z.baseOpen
    letI := z.V_sourceOpen
    letI := z.etaleS
    letI := z.V.ambientOpen
    obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.mp hz
    refine Scheme.Hom.mem_opensRange.mpr ⟨
      (Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L))) p, ?_⟩
    have h := congrArg (fun g : Spec (CommRingCat.of z.L) ⟶ B.P => g p) z.V.cartesian.w
    simpa only [Scheme.Hom.comp_apply, hp] using h.symm
  letI := z₁.commRingR
  letI := z₁.commRingK
  letI := z₁.commRingL
  letI := z₁.algebraRK
  letI := z₁.algebraRL
  letI := z₁.baseOpen
  letI := z₁.U.ambientOpen
  letI := z₁.V.ambientOpen
  letI := z₂.commRingR
  letI := z₂.commRingK
  letI := z₂.commRingL
  letI := z₂.algebraRK
  letI := z₂.algebraRL
  letI := z₂.baseOpen
  letI := z₂.U.ambientOpen
  letI := z₂.V.ambientOpen
  have hyBaseS : (B.e ≫ f) y ∈ z₁.base.opensRange ⊓ z₂.base.opensRange :=
    ⟨hBase z₁ (hle₁ hy), hBase z₂ (hle₂ hy)⟩
  obtain ⟨_, ⟨Ub, hUb, rfl⟩, hyUb, hUb_le⟩ :=
    (Scheme.isBasis_affineOpens S).exists_subset_of_mem_open hyBaseS
      (z₁.base.opensRange ⊓ z₂.base.opensRange).isOpen
  obtain ⟨s₁, s₂, hS_eq, hS_le, hyS⟩ :=
    exists_commonBasicOpen_of_two (O := Ub) (U₁ := z₁.base.opensRange)
      (U₂ := z₂.base.opensRange) (isAffineOpen_opensRange z₁.base)
      (isAffineOpen_opensRange z₂.base) hyUb hyBaseS.1 hyBaseS.2
  have hpA_O : A.p ((r ≫ A.i) y) ∈ S.basicOpen s₁ := by
    have hfactor : r ≫ A.i ≫ A.p = B.e ≫ f := by
      rw [A.comm, ← Category.assoc, hr]
    have h2 : (r ≫ A.i ≫ A.p) y ∈ S.basicOpen s₁ := by
      rw [hfactor]
      exact hyS
    exact h2
  obtain ⟨a₁, a₂, hA_eq, hA_le, hpA⟩ :=
    exists_commonBasicOpen_of_two (O := A.p ⁻¹ᵁ S.basicOpen s₁)
      (U₁ := z₁.U.ambient.opensRange) (U₂ := z₂.U.ambient.opensRange)
      (isAffineOpen_opensRange z₁.U.ambient) (isAffineOpen_opensRange z₂.U.ambient)
      hpA_O (hAmbA z₁ (hle₁ hy)) (hAmbA z₂ (hle₂ hy))
  let Or : B.P.Opens :=
    ⟨(B.i.base '' (r ⁻¹ᵁ (A.i ⁻¹ᵁ A.P.basicOpen a₁) : Set B.W)ᶜ)ᶜ,
      (B.i.isClosedEmbedding.isClosedMap _
        (r ⁻¹ᵁ (A.i ⁻¹ᵁ A.P.basicOpen a₁)).isOpen.isClosed_compl).isOpen_compl⟩
  have hOr_pre : B.i ⁻¹ᵁ Or = r ⁻¹ᵁ (A.i ⁻¹ᵁ A.P.basicOpen a₁) := by
    ext w
    change B.i.base w ∉ B.i.base '' (r ⁻¹ᵁ (A.i ⁻¹ᵁ A.P.basicOpen a₁) : Set B.W)ᶜ ↔
      w ∈ r ⁻¹ᵁ (A.i ⁻¹ᵁ A.P.basicOpen a₁)
    constructor
    · intro h
      by_contra hw
      exact h ⟨w, hw, rfl⟩
    · rintro hw ⟨w', hw', hEq⟩
      exact hw' (B.i.isClosedEmbedding.injective hEq ▸ hw)
  let Ov : B.P.Opens :=
    ⟨(B.i.base '' (V' : Set B.W)ᶜ)ᶜ,
      (B.i.isClosedEmbedding.isClosedMap _ V'.isOpen.isClosed_compl).isOpen_compl⟩
  have hOv_pre : B.i ⁻¹ᵁ Ov = V' := by
    ext w
    change B.i.base w ∉ B.i.base '' (V' : Set B.W)ᶜ ↔ w ∈ V'
    constructor
    · intro h
      by_contra hw
      exact h ⟨w, hw, rfl⟩
    · rintro hw ⟨w', hw', hEq⟩
      exact hw' (B.i.isClosedEmbedding.injective hEq ▸ hw)
  have hyOr : B.i y ∈ Or := by
    have h1 : y ∈ B.i ⁻¹ᵁ Or := by
      rw [hOr_pre]
      exact hpA
    exact h1
  have hyOv : B.i y ∈ Ov := by
    have h1 : y ∈ B.i ⁻¹ᵁ Ov := by
      rw [hOv_pre]
      exact hy
    exact h1
  have hpB_O : B.i y ∈ (B.p ⁻¹ᵁ S.basicOpen s₁) ⊓ Or ⊓ Ov := by
    refine ⟨⟨?_, hyOr⟩, hyOv⟩
    have h2 : (B.i ≫ B.p) y ∈ S.basicOpen s₁ := by
      rw [B.comm]
      exact hyS
    exact h2
  obtain ⟨b₁, b₂, hB_eq, hB_le, hpB⟩ :=
    exists_commonBasicOpen_of_two (O := (B.p ⁻¹ᵁ S.basicOpen s₁) ⊓ Or ⊓ Ov)
      (U₁ := z₁.V.ambient.opensRange) (U₂ := z₂.V.ambient.opensRange)
      (isAffineOpen_opensRange z₁.V.ambient) (isAffineOpen_opensRange z₂.V.ambient)
      hpB_O (hAmbB z₁ (hle₁ hy)) (hAmbB z₂ (hle₂ hy))
  refine ⟨S.basicOpen s₁, s₁, s₂, A.P.basicOpen a₁, a₁, a₂, B.P.basicOpen b₁, b₁, b₂,
    B.i ⁻¹ᵁ B.P.basicOpen b₁, rfl, hS_eq.symm, rfl, hA_eq.symm, rfl, hB_eq.symm,
    hyS, hpA, hpB, hpB, rfl, hA_le, ?_, ?_⟩
  · intro w hw
    exact (hB_le hw).1.1
  · intro w hw
    have hwB : B.i.base w ∈ B.P.basicOpen b₁ := hw
    refine ⟨?_, ?_⟩
    · have h1 : w ∈ B.i ⁻¹ᵁ Ov := (hB_le hwB).2
      rwa [hOv_pre] at h1
    · have h1 : w ∈ B.i ⁻¹ᵁ Or := (hB_le hwB).1.2
      rwa [hOr_pre] at h1

/-- Shared affine presentations of the two charts over fixed affine opens `W_S`, `W_A`, `W_B`,
with the coefficient algebras on the base and source section rings, the scalar tower,
étaleness of the map between the source rings, and the compatibility with `r`. Neither old
affine local datum is needed. -/
private theorem exists_common_affine_presentations
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    [IsClosedImmersion A.i] [IsClosedImmersion B.i]
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    {W_S : S.Opens} (hWS : IsAffineOpen W_S)
    {W_A : A.P.Opens} (hWA : IsAffineOpen W_A) (hWA_le : W_A ≤ A.p ⁻¹ᵁ W_S)
    {W_B : B.P.Opens} (hWB : IsAffineOpen W_B) (hWB_le : W_B ≤ B.p ⁻¹ᵁ W_S)
    (hle_r : B.i ⁻¹ᵁ W_B ≤ r ⁻¹ᵁ (A.i ⁻¹ᵁ W_A)) :
    ∃ (algRK : Algebra Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A))
      (algRL : Algebra Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B))
      (algKL : Algebra Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))
      (tower : by
        letI := algRK
        letI := algRL
        letI := algKL
        exact IsScalarTower Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))
      (hetale : by
        letI := algKL
        exact Algebra.Etale Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)),
      by
        letI := algRK
        letI := algRL
        letI := algKL
        letI := tower
        letI := hetale
        exact ∃ (Ustar : AffineLCIChartPresentation A (B := Γ(A.W, A.i ⁻¹ᵁ W_A)) hWS.fromSpec)
          (Vstar : AffineLCIChartPresentation B (B := Γ(B.W, B.i ⁻¹ᵁ W_B)) hWS.fromSpec),
          Spec.map (CommRingCat.ofHom
              (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source =
            Vstar.source ≫ r ∧
          Ustar.source = (hWA.preimage A.i).fromSpec ∧
          Vstar.source = (hWB.preimage B.i).fromSpec ∧
          (∃ e : Γ(A.P, W_A) ≃+* Ustar.extension.Ring,
            Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWA.fromSpec = Ustar.ambient) ∧
          (∃ e : Γ(B.P, W_B) ≃+* Vstar.extension.Ring,
            Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWB.fromSpec = Vstar.ambient) := by
  have hleA_src : A.i ⁻¹ᵁ W_A ≤ (A.e ≫ f) ⁻¹ᵁ W_S := by
    intro w hw
    have h1 : A.p.base (A.i.base w) ∈ W_S := hWA_le hw
    have hcomm : (A.e ≫ f).base w = A.p.base (A.i.base w) := by
      have h := congrArg (fun g : A.W ⟶ S => g.base w) A.comm
      simpa only [Scheme.Hom.comp_apply] using h.symm
    show (A.e ≫ f).base w ∈ W_S
    rw [hcomm]
    exact h1
  let ringRK : Γ(S, W_S) →+* Γ(A.W, A.i ⁻¹ᵁ W_A) :=
    ((A.e ≫ f).appLE W_S (A.i ⁻¹ᵁ W_A) hleA_src).hom
  let ringKL : Γ(A.W, A.i ⁻¹ᵁ W_A) →+* Γ(B.W, B.i ⁻¹ᵁ W_B) :=
    (r.appLE (A.i ⁻¹ᵁ W_A) (B.i ⁻¹ᵁ W_B) hle_r).hom
  letI algRK : Algebra Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A) := ringRK.toAlgebra
  letI algKL : Algebra Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B) := ringKL.toAlgebra
  letI algRL : Algebra Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B) :=
    (ringKL.comp ringRK).toAlgebra
  have hA_over : (hWA.preimage A.i).fromSpec ≫ A.e ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A))) ≫
        hWS.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec (A.e ≫ f) hWS (hWA.preimage A.i) hleA_src).symm
  have hr_spec : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
        (hWA.preimage A.i).fromSpec =
      (hWB.preimage B.i).fromSpec ≫ r :=
    IsAffineOpen.SpecMap_appLE_fromSpec r (hWA.preimage A.i) (hWB.preimage B.i) hle_r
  have hB_over : (hWB.preimage B.i).fromSpec ≫ B.e ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
        hWS.fromSpec := by
    calc (hWB.preimage B.i).fromSpec ≫ B.e ≫ f
        = ((hWB.preimage B.i).fromSpec ≫ r) ≫ A.e ≫ f := by
          rw [← hr]
          simp only [Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom
              (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
            (hWA.preimage A.i).fromSpec) ≫ A.e ≫ f := by rw [← hr_spec]
      _ = Spec.map (CommRingCat.ofHom
              (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
            ((hWA.preimage A.i).fromSpec ≫ A.e ≫ f) := by
          simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom
              (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A))) ≫
              hWS.fromSpec) := by rw [hA_over]
      _ = Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
            hWS.fromSpec := by
          rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨Ustar, hambA, hsrcA⟩ :=
    exists_affineLCIChartPresentation_of_opens A hWS hWA hWA_le hA_over
  obtain ⟨Vstar, hambB, hsrcB⟩ :=
    exists_affineLCIChartPresentation_of_opens B hWS hWB hWB_le hB_over
  have hrstar : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source =
      Vstar.source ≫ r := by
    rw [hsrcA, hsrcB]
    exact hr_spec
  have htower : IsScalarTower Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hetale : Algebra.Etale Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B) := by
    letI : IsOpenImmersion Ustar.source := Ustar.sourceOpen
    have hcomp : Etale (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source) := by
      rw [hrstar]
      letI : IsOpenImmersion Vstar.source := Vstar.sourceOpen
      infer_instance
    have h2 : Etale (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)))) :=
      Etale.of_comp _ Ustar.source
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h2)
  exact ⟨algRK, algRL, algKL, htower, hetale, Ustar, Vstar, hrstar, hsrcA, hsrcB, hambA, hambB⟩

/-- For one affine local comparison datum `z` and the shared smaller presentations `Ustar`
and `Vstar`, with restriction homs `resU` and `resV` localizing away from `g` and `h`, the
base localization away from `s`, and the compatibility `hKL`, the restriction map
`Spec.map` of `z.L` to the smaller source ring is an open immersion whose range is the basic
open of the image of `liftV(h) * liftU(g) * image(s)` under the old quotient of `T`. -/
private theorem commonRefinement_source_range
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {Rstar Kstar Lstar : Type u}
    [CommRing Rstar] [CommRing Kstar] [CommRing Lstar]
    [Algebra Rstar Kstar] [Algebra Rstar Lstar] [Algebra Kstar Lstar]
    [IsScalarTower Rstar Kstar Lstar]
    [algebraZR : @Algebra z.R Rstar z.commRingR.toCommSemiring inferInstance]
    [algebraZK : @Algebra z.K Kstar z.commRingK.toCommSemiring inferInstance]
    [algebraZL : @Algebra z.L Lstar z.commRingL.toCommSemiring inferInstance]
    [algebraZRK : @Algebra z.R Kstar z.commRingR.toCommSemiring inferInstance]
    [algebraZRL : @Algebra z.R Lstar z.commRingR.toCommSemiring inferInstance]
    [scalarTowerZRK : IsScalarTower z.R Rstar Kstar]
    [scalarTowerZRL : IsScalarTower z.R Rstar Lstar]
    {baseStar : Spec (CommRingCat.of Rstar) ⟶ S}
    (Ustar : AffineLCIChartPresentation A (B := Kstar) baseStar)
    (Vstar : AffineLCIChartPresentation B (B := Lstar) baseStar)
    (resU : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact z.U.extension.Hom Ustar.extension)
    (resV : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact z.V.extension.Hom Vstar.extension)
    (hσVsrc : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar)) ≫ z.V.source =
        Vstar.source)
    (hσVamb : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ z.V.ambient = Vstar.ambient)
    (g : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      exact z.U.extension.Ring)
    (h : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      exact z.V.extension.Ring)
    (s : z.R)
    (hg : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact @IsLocalization.Away z.U.extension.Ring _ g Ustar.extension.Ring _
        resU.toRingHom.toAlgebra)
    (hh : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact @IsLocalization.Away z.V.extension.Ring _ h Vstar.extension.Ring _
        resV.toRingHom.toAlgebra)
    (hs : by
      letI := z.commRingR
      exact IsLocalization.Away s Rstar)
    (hKL : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact ∀ k : z.K, algebraMap z.L Lstar (algebraMap z.K z.L k) =
        algebraMap Kstar Lstar (algebraMap z.K Kstar k)) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact ∃ hρ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))),
        @Scheme.Hom.opensRange _ _
          (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))) hρ =
          (PrimeSpectrum.basicOpen (algebraMap z.T.extension.Ring z.L
            (z.liftV.toRingHom h * z.liftU.toRingHom g *
              algebraMap z.R z.T.extension.Ring s)) :
            (Spec (CommRingCat.of z.L)).Opens) := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  letI := z.U.ambientOpen
  letI := z.U.sourceOpen
  letI := z.V.ambientOpen
  letI := z.T.ambientOpen
  letI := z.T.sourceOpen
  letI : Algebra z.U.extension.Ring Ustar.extension.Ring := resU.toRingHom.toAlgebra
  letI : Algebra z.V.extension.Ring Vstar.extension.Ring := resV.toRingHom.toAlgebra
  letI := hg
  letI := hh
  letI := hs
  have hRing : (algebraMap z.L Lstar).comp (algebraMap z.V.extension.Ring z.L) =
      (algebraMap Vstar.extension.Ring Lstar).comp resV.toRingHom := by
    ext y
    simp only [RingHom.comp_apply]
    exact (resV.algebraMap_toRingHom y).symm
  have he : Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)) =
      Spec.map (CommRingCat.ofHom (algebraMap Vstar.extension.Ring Lstar)) ≫
        Spec.map (CommRingCat.ofHom resV.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hRing]
  have hOuter : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar)) ≫
        z.V.source)
      (Spec.map (CommRingCat.ofHom (algebraMap Vstar.extension.Ring Lstar))) B.i
      (Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ z.V.ambient) := by
    rw [hσVsrc, hσVamb]
    exact Vstar.cartesian
  have hsmall : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar)))
      (Spec.map (CommRingCat.ofHom (algebraMap Vstar.extension.Ring Lstar)))
      (Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L)))
      (Spec.map (CommRingCat.ofHom resV.toRingHom)) :=
    (IsPullback.paste_horiz_iff z.V.cartesian he).mp hOuter
  have hresVopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom resV.toRingHom)) := by
    simpa using IsOpenImmersion.of_isLocalization (R := z.V.extension.Ring)
      (S := Vstar.extension.Ring) h
  have hρopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))) :=
    MorphismProperty.of_isPullback hsmall.flip hresVopen
  letI := hρopen
  letI := hresVopen
  have hrange_resV : (Spec.map (CommRingCat.ofHom resV.toRingHom)).opensRange =
      PrimeSpectrum.basicOpen h := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
      refine (PrimeSpectrum.mem_basicOpen h p).mpr ?_
      rw [← hq]
      intro hmem
      have hmem2 : resV.toRingHom h ∈ q.asIdeal := hmem
      have hunit : IsUnit (resV.toRingHom h) :=
        IsLocalization.Away.algebraMap_isUnit (S := Vstar.extension.Ring) h
      exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hmem2 hunit)
    · intro hp
      have hp : h ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen h p).mp hp
      have hmem : p ∈ Set.range
          (PrimeSpectrum.comap (algebraMap z.V.extension.Ring Vstar.extension.Ring)) := by
        rw [PrimeSpectrum.localization_away_comap_range Vstar.extension.Ring h]
        exact hp
      obtain ⟨q, hq⟩ := hmem
      refine Scheme.Hom.mem_opensRange.mpr ⟨q, ?_⟩
      have hq2 : PrimeSpectrum.comap (algebraMap z.V.extension.Ring Vstar.extension.Ring) q =
          p := hq
      rw [← hq2]
      rfl
  have hρrange1 : (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))).opensRange =
      PrimeSpectrum.basicOpen (algebraMap z.V.extension.Ring z.L h) := by
    have h2 : (Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L))) ⁻¹ᵁ
          (Spec.map (CommRingCat.ofHom resV.toRingHom)).opensRange =
        (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))).opensRange := by
      simpa using
        (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hsmall.flip ⊤).symm
    rw [hrange_resV] at h2
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap z.V.extension.Ring z.L))) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen h :
          (Spec (CommRingCat.of z.V.extension.Ring)).Opens) =
        PrimeSpectrum.basicOpen (algebraMap z.V.extension.Ring z.L h) := by
      ext p
      simp only [Scheme.Hom.mem_preimage, PrimeSpectrum.mem_basicOpen]
      exact Iff.rfl
    rw [h3] at h2
    exact h2.symm
  have hπV : algebraMap z.T.extension.Ring z.L (z.liftV.toRingHom h) =
      algebraMap z.V.extension.Ring z.L h := by
    have h1 := z.liftV.algebraMap_toRingHom h
    simpa using h1
  have hunitU : IsUnit (algebraMap z.L Lstar
      (algebraMap z.T.extension.Ring z.L (z.liftU.toRingHom g))) := by
    have hresU_g : IsUnit (resU.toRingHom g) :=
      IsLocalization.Away.algebraMap_isUnit (S := Ustar.extension.Ring) g
    have e1 : algebraMap z.L Lstar
          (algebraMap z.T.extension.Ring z.L (z.liftU.toRingHom g)) =
        algebraMap Kstar Lstar
          (algebraMap z.K Kstar (algebraMap z.U.extension.Ring z.K g)) := by
      rw [z.liftU.algebraMap_toRingHom]
      exact hKL _
    have e2 : algebraMap Kstar Lstar
          (algebraMap z.K Kstar (algebraMap z.U.extension.Ring z.K g)) =
        algebraMap Kstar Lstar
          (algebraMap Ustar.extension.Ring Kstar (resU.toRingHom g)) := by
      rw [resU.algebraMap_toRingHom]
    rw [e1, e2]
    exact (hresU_g.map (algebraMap Ustar.extension.Ring Kstar)).map
      (algebraMap Kstar Lstar)
  have hunitS : IsUnit (algebraMap z.L Lstar
      (algebraMap z.T.extension.Ring z.L (algebraMap z.R z.T.extension.Ring s))) := by
    have e1 : algebraMap z.T.extension.Ring z.L (algebraMap z.R z.T.extension.Ring s) =
        algebraMap z.R z.L s :=
      (IsScalarTower.algebraMap_apply z.R z.T.extension.Ring z.L s).symm
    have ebase : algebraMap z.L Lstar (algebraMap z.R z.L s) =
        algebraMap Rstar Lstar (algebraMap z.R Rstar s) := by
      have h1 := resV.algebraMap_toRingHom (algebraMap z.R z.V.extension.Ring s)
      have t1 : algebraMap Vstar.extension.Ring Lstar
            (algebraMap Rstar Vstar.extension.Ring (algebraMap z.R Rstar s)) =
          algebraMap Rstar Lstar (algebraMap z.R Rstar s) :=
        (IsScalarTower.algebraMap_apply Rstar Vstar.extension.Ring Lstar
          (algebraMap z.R Rstar s)).symm
      have t2 : algebraMap z.V.extension.Ring z.L (algebraMap z.R z.V.extension.Ring s) =
          algebraMap z.R z.L s :=
        (IsScalarTower.algebraMap_apply z.R z.V.extension.Ring z.L s).symm
      rw [resV.toRingHom_algebraMap, t1, t2] at h1
      exact h1.symm
    rw [e1, ebase]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Rstar) s).map
      (algebraMap Rstar Lstar)
  have hleU : (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))).opensRange ≤
      PrimeSpectrum.basicOpen (algebraMap z.T.extension.Ring z.L (z.liftU.toRingHom g)) := by
    intro p hp
    obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    refine (PrimeSpectrum.mem_basicOpen _ p).mpr ?_
    intro hmem
    have hmem' : algebraMap z.T.extension.Ring z.L (z.liftU.toRingHom g) ∈
        Ideal.comap (algebraMap z.L Lstar) q.asIdeal := by
      have h3 : PrimeSpectrum.comap (algebraMap z.L Lstar) q = p := hq
      have h4 : (PrimeSpectrum.comap (algebraMap z.L Lstar) q).asIdeal =
          Ideal.comap (algebraMap z.L Lstar) q.asIdeal := rfl
      rw [← h4, h3]
      exact hmem
    have hmem2 : algebraMap z.L Lstar
        (algebraMap z.T.extension.Ring z.L (z.liftU.toRingHom g)) ∈ q.asIdeal :=
      Ideal.mem_comap.mp hmem'
    exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hmem2 hunitU)
  have hleS : (Spec.map (CommRingCat.ofHom (algebraMap z.L Lstar))).opensRange ≤
      PrimeSpectrum.basicOpen
        (algebraMap z.T.extension.Ring z.L (algebraMap z.R z.T.extension.Ring s)) := by
    intro p hp
    obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    refine (PrimeSpectrum.mem_basicOpen _ p).mpr ?_
    intro hmem
    have hmem' : algebraMap z.T.extension.Ring z.L (algebraMap z.R z.T.extension.Ring s) ∈
        Ideal.comap (algebraMap z.L Lstar) q.asIdeal := by
      have h3 : PrimeSpectrum.comap (algebraMap z.L Lstar) q = p := hq
      have h4 : (PrimeSpectrum.comap (algebraMap z.L Lstar) q).asIdeal =
          Ideal.comap (algebraMap z.L Lstar) q.asIdeal := rfl
      rw [← h4, h3]
      exact hmem
    have hmem2 : algebraMap z.L Lstar
        (algebraMap z.T.extension.Ring z.L (algebraMap z.R z.T.extension.Ring s)) ∈
        q.asIdeal :=
      Ideal.mem_comap.mp hmem'
    exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hmem2 hunitS)
  have hD : PrimeSpectrum.basicOpen (algebraMap z.T.extension.Ring z.L
        (z.liftV.toRingHom h * z.liftU.toRingHom g *
          algebraMap z.R z.T.extension.Ring s)) =
      PrimeSpectrum.basicOpen (algebraMap z.V.extension.Ring z.L h) := by
    rw [map_mul, map_mul, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul, hπV]
    apply le_antisymm
    · exact inf_le_left.trans inf_le_left
    · apply le_inf
      · apply le_inf le_rfl
        rw [← hρrange1]
        exact hleU
      · rw [← hρrange1]
        exact hleS
  refine ⟨hρopen, ?_⟩
  rw [hρrange1, ← hD]

/-- Base localization at a principal open inside the range of an open immersion
`b : Spec R ⟶ S`: the sections over `S.basicOpen u` form the localization of `R`
away from the element corresponding to `u`, compatibly with `b`. -/
private theorem commonRefinement_base_localization
    {S : Scheme.{u}} {R : Type u} [CommRing R]
    (b : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion b]
    (u : Γ(S, b.opensRange)) :
    ∃ (alg : Algebra R Γ(S, S.basicOpen u)) (s : R),
      @IsLocalization.Away R _ s Γ(S, S.basicOpen u) _ alg ∧
      Spec.map (CommRingCat.ofHom
          (@algebraMap R Γ(S, S.basicOpen u) _ _ alg)) ≫ b =
        ((isAffineOpen_opensRange b).basicOpen u).fromSpec := by
  let hU : IsAffineOpen b.opensRange := isAffineOpen_opensRange b
  let hW : IsAffineOpen (S.basicOpen u) := hU.basicOpen u
  obtain ⟨e, he⟩ := exists_ringEquiv_opensRange_specMap b
  let hle : S.basicOpen u ≤ b.opensRange := S.basicOpen_le u
  let rest : Γ(S, b.opensRange) →+* Γ(S, S.basicOpen u) :=
    (S.presheaf.map (homOfLE hle).op).hom
  letI : Algebra Γ(S, b.opensRange) Γ(S, S.basicOpen u) := rest.toAlgebra
  letI : Algebra R Γ(S, S.basicOpen u) := (rest.comp e.toRingHom).toAlgebra
  haveI hlocU : IsLocalization.Away u Γ(S, S.basicOpen u) :=
    hU.isLocalization_basicOpen u
  have hM : (Submonoid.powers (e.symm u)).map e.toRingHom =
      Submonoid.powers u := by
    rw [Submonoid.map_powers]
    show Submonoid.powers (e (e.symm u)) = Submonoid.powers u
    rw [e.apply_symm_apply]
  have hcompat : ∀ x : R, algebraMap R Γ(S, S.basicOpen u) x =
      algebraMap Γ(S, b.opensRange) Γ(S, S.basicOpen u) (e x) := fun x => rfl
  have hloc : IsLocalization.Away (e.symm u) Γ(S, S.basicOpen u) :=
    IsLocalization.of_ringEquiv_left e hM hcompat
  have htri : Spec.map (CommRingCat.ofHom (algebraMap R Γ(S, S.basicOpen u))) ≫ b =
      hW.fromSpec := by
    calc Spec.map (CommRingCat.ofHom (algebraMap R Γ(S, S.basicOpen u))) ≫ b
        = Spec.map (CommRingCat.ofHom rest) ≫
            Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b := by
          simp only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp,
            Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom rest) ≫ hU.fromSpec := by rw [he]
      _ = hW.fromSpec :=
          IsAffineOpen.map_fromSpec hU hW (homOfLE hle).op
  exact ⟨inferInstance, e.symm u, hloc, htri⟩

/-- Restrict one affine local comparison datum to the shared presentations over the
principal neighbourhoods: change-of-ring algebras, restriction homs for U, V, and T,
the restricted T presentation, restricted lifts, and all Spec triangles, hKL, and lift
compatibilities. -/
private theorem commonRefinement_restrict_datum_uv
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {W_S : S.Opens} (hWS : IsAffineOpen W_S)
    {W_A : A.P.Opens} (hWA : IsAffineOpen W_A)
    {W_B : B.P.Opens} (hWB : IsAffineOpen W_B)
    [Algebra Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A)] [Algebra Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [Algebra Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [IsScalarTower Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [Algebra.Etale Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [IsClosedImmersion A.i] [IsClosedImmersion B.i]
    (Ustar : AffineLCIChartPresentation A (B := Γ(A.W, A.i ⁻¹ᵁ W_A)) hWS.fromSpec)
    (Vstar : AffineLCIChartPresentation B (B := Γ(B.W, B.i ⁻¹ᵁ W_B)) hWS.fromSpec)
    (hrstar : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source =
      Vstar.source ≫ r)
    (hUstar_src : Ustar.source = (hWA.preimage A.i).fromSpec)
    (hVstar_src : Vstar.source = (hWB.preimage B.i).fromSpec)
    (hUstar_amb : ∃ e : Γ(A.P, W_A) ≃+* Ustar.extension.Ring,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWA.fromSpec = Ustar.ambient)
    (hVstar_amb : ∃ e : Γ(B.P, W_B) ≃+* Vstar.extension.Ring,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWB.fromSpec = Vstar.ambient)
    (s₁ : by
      letI := z.commRingR
      letI := z.baseOpen
      exact Γ(S, z.base.opensRange)) (hs₁ : S.basicOpen s₁ = W_S)
    (a₁ : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      letI := z.U.ambientOpen
      exact Γ(A.P, z.U.ambient.opensRange)) (ha₁ : A.P.basicOpen a₁ = W_A)
    (b₁ : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := z.V.ambientOpen
      exact Γ(B.P, z.V.ambient.opensRange)) (hb₁ : B.P.basicOpen b₁ = W_B) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      letI := z.U.ambientOpen
      letI := z.V.ambientOpen
      exact ∃ (algZR : Algebra z.R Γ(S, W_S))
        (algZK : Algebra z.K Γ(A.W, A.i ⁻¹ᵁ W_A))
        (algZL : Algebra z.L Γ(B.W, B.i ⁻¹ᵁ W_B))
        (algZRK : Algebra z.R Γ(A.W, A.i ⁻¹ᵁ W_A))
        (algZRL : Algebra z.R Γ(B.W, B.i ⁻¹ᵁ W_B))
        (towerZK : by
          letI := algZRK
          exact IsScalarTower z.R Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A))
        (towerZL : by
          letI := algZRL
          exact IsScalarTower z.R Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B))
        (s : z.R) (g : z.U.extension.Ring) (h : z.V.extension.Ring),
        by
          letI := algZR
          letI := algZK
          letI := algZL
          letI := algZRK
          letI := algZRL
          letI := towerZK
          letI := towerZL
          exact ∃ (resU : z.U.extension.Hom Ustar.extension)
            (resV : z.V.extension.Hom Vstar.extension),
            @IsLocalization.Away z.R _ s Γ(S, W_S) _ algZR ∧
            Spec.map (CommRingCat.ofHom (algebraMap z.R Γ(S, W_S))) ≫ z.base =
              hWS.fromSpec ∧
            @IsLocalization.Away z.U.extension.Ring _ g Ustar.extension.Ring _
              resU.toRingHom.toAlgebra ∧
            @IsLocalization.Away z.V.extension.Ring _ h Vstar.extension.Ring _
              resV.toRingHom.toAlgebra ∧
            Spec.map (CommRingCat.ofHom (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ W_A))) ≫
              z.U.source = Ustar.source ∧
            Spec.map (CommRingCat.ofHom resU.toRingHom) ≫ z.U.ambient =
              Ustar.ambient ∧
            Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
              z.V.source = Vstar.source ∧
            Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ z.V.ambient =
              Vstar.ambient ∧
            (∀ k : z.K, algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.K z.L k) =
              algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)
                (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ W_A) k)) ∧
            (∀ r : z.R, algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.R z.L r) =
              algebraMap Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.R Γ(S, W_S) r)) := by

  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  letI := z.U.ambientOpen
  letI := z.U.sourceOpen
  letI := z.V.ambientOpen
  subst hs₁
  subst ha₁
  subst hb₁
  obtain ⟨alg_b, s, hsAway, hb_spec⟩ := commonRefinement_base_localization z.base s₁
  letI := alg_b
  letI := hsAway
  letI : IsOpenImmersion hWS.fromSpec := hWS.isOpenImmersion_fromSpec
  obtain ⟨e_U, he_U⟩ := exists_ringEquiv_opensRange_specMap z.U.ambient
  obtain ⟨algKU, algRU, towerU, resU, ⟨g, hgAway⟩, hσK, hσUamb⟩ :=
    exists_extensionHom_of_basicOpen A z.U hWS hWA hb_spec Ustar hUstar_src hUstar_amb
      ⟨e_U.symm a₁, e_U, he_U, by simp⟩
  obtain ⟨e_V, he_V⟩ := exists_ringEquiv_opensRange_specMap z.V.ambient
  obtain ⟨algLV, algRV, towerV, resV, ⟨h, hhAway⟩, hσVsrc, hσVamb⟩ :=
    exists_extensionHom_of_basicOpen B z.V hWS hWB hb_spec Vstar hVstar_src hVstar_amb
      ⟨e_V.symm b₁, e_V, he_V, by simp⟩
  letI := algKU
  letI := algLV
  letI := algRU
  letI := algRV
  letI := towerU
  letI := towerV
  have hKL : ∀ k : z.K,
      algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁) (algebraMap z.K z.L k) =
        algebraMap Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁) Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁)
          (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁) k) := by
    have h1 : Spec.map (CommRingCat.ofHom
          (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source =
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁)
            Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁))) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁))) ≫ z.U.source := by
      calc Spec.map (CommRingCat.ofHom
              (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source
          = Vstar.source ≫ r := by
            rw [z.hr_source, ← Category.assoc, hσVsrc]
        _ = Spec.map (CommRingCat.ofHom
              (algebraMap Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁)
                Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁))) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁))) ≫ z.U.source := by
            rw [← hrstar, ← hσK, ← Category.assoc]
    have hspec : Spec.map (CommRingCat.ofHom
          ((algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁)).comp
            (algebraMap z.K z.L))) ≫ z.U.source =
        Spec.map (CommRingCat.ofHom
          ((algebraMap Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁)
            Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁)).comp
            (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ A.P.basicOpen a₁)))) ≫ z.U.source := by
      simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using h1
    have hcancel := (cancel_mono z.U.source).mp hspec
    have hHom := Spec.map_injective hcancel
    intro k
    have hk := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) k
    simpa using hk
  have hcommR : ∀ r : z.R,
      algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁) (algebraMap z.R z.L r) =
        algebraMap Γ(S, S.basicOpen s₁) Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁)
          (algebraMap z.R Γ(S, S.basicOpen s₁) r) := by
    intro r
    have h1 := resV.algebraMap_toRingHom (algebraMap z.R z.V.extension.Ring r)
    have t1 : algebraMap Vstar.extension.Ring Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁)
          (algebraMap Γ(S, S.basicOpen s₁) Vstar.extension.Ring
            (algebraMap z.R Γ(S, S.basicOpen s₁) r)) =
        algebraMap Γ(S, S.basicOpen s₁) Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁)
          (algebraMap z.R Γ(S, S.basicOpen s₁) r) :=
      (IsScalarTower.algebraMap_apply Γ(S, S.basicOpen s₁) Vstar.extension.Ring
        Γ(B.W, B.i ⁻¹ᵁ B.P.basicOpen b₁) _).symm
    have t2 : algebraMap z.V.extension.Ring z.L (algebraMap z.R z.V.extension.Ring r) =
        algebraMap z.R z.L r :=
      (IsScalarTower.algebraMap_apply z.R z.V.extension.Ring z.L r).symm
    rw [resV.toRingHom_algebraMap, t1, t2] at h1
    exact h1.symm
  exact ⟨alg_b, algKU, algLV, algRU, algRV, towerU, towerV, s, g, h, resU, resV,
    hsAway, hb_spec, hgAway, hhAway, hσK, hσUamb, hσVsrc, hσVamb, hKL, hcommR⟩


/-- Restrict z.T to the shared coefficient ring at the product denominator and
restrict the two lifts of z to the restricted presentation. -/
private theorem commonRefinement_restrict_datum_T
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {W_S : S.Opens} (hWS : IsAffineOpen W_S)
    {W_A : A.P.Opens} (hWA : IsAffineOpen W_A)
    {W_B : B.P.Opens} (hWB : IsAffineOpen W_B)
    [Algebra Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A)] [Algebra Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [Algebra Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [IsScalarTower Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [Algebra.Etale Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    (Ustar : AffineLCIChartPresentation A (B := Γ(A.W, A.i ⁻¹ᵁ W_A)) hWS.fromSpec)
    (Vstar : AffineLCIChartPresentation B (B := Γ(B.W, B.i ⁻¹ᵁ W_B)) hWS.fromSpec)
    (alg_b : by
      letI := z.commRingR
      exact Algebra z.R Γ(S, W_S))
    (algKU : by
      letI := z.commRingK
      exact Algebra z.K Γ(A.W, A.i ⁻¹ᵁ W_A))
    (algLV : by
      letI := z.commRingL
      exact Algebra z.L Γ(B.W, B.i ⁻¹ᵁ W_B))
    (algRU : by
      letI := z.commRingR
      exact Algebra z.R Γ(A.W, A.i ⁻¹ᵁ W_A))
    (algRV : by
      letI := z.commRingR
      exact Algebra z.R Γ(B.W, B.i ⁻¹ᵁ W_B))
    (towerU : by
      letI := z.commRingR
      letI := alg_b
      letI := algRU
      exact IsScalarTower z.R Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A))
    (towerV : by
      letI := z.commRingR
      letI := alg_b
      letI := algRV
      exact IsScalarTower z.R Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B))
    (s : z.R)
    (hsAway : @IsLocalization.Away z.R z.commRingR.toCommSemiring s Γ(S, W_S) _ alg_b)
    (hb_spec : by
      letI := z.commRingR
      exact Spec.map (CommRingCat.ofHom
        (@algebraMap z.R Γ(S, W_S) z.commRingR.toCommSemiring _ alg_b)) ≫ z.base =
        hWS.fromSpec)
    (g : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      exact z.U.extension.Ring)
    (h : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      exact z.V.extension.Ring)
    (resU : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      letI := alg_b
      letI := algKU
      exact z.U.extension.Hom Ustar.extension)
    (resV : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := alg_b
      letI := algLV
      exact z.V.extension.Hom Vstar.extension)
    (hgAway : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      letI := alg_b
      letI := algKU
      exact @IsLocalization.Away z.U.extension.Ring _ g Ustar.extension.Ring _
        resU.toRingHom.toAlgebra)
    (hhAway : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := alg_b
      letI := algLV
      exact @IsLocalization.Away z.V.extension.Ring _ h Vstar.extension.Ring _
        resV.toRingHom.toAlgebra)
    (hσVsrc : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := algLV
      exact Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
        z.V.source = Vstar.source)
    (hσVamb : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := alg_b
      letI := algLV
      exact Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ z.V.ambient = Vstar.ambient)
    (hKL : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraKL
      letI := algKU
      letI := algLV
      exact ∀ k : z.K, algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.K z.L k) =
        algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)
          (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ W_A) k))
    (hcommR : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := alg_b
      letI := algLV
      exact ∀ r : z.R, algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.R z.L r) =
        algebraMap Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.R Γ(S, W_S) r))
    (hρ : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := algLV
      exact IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B)))))
    (hrange : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := algKU
      letI := algLV
      exact @Scheme.Hom.opensRange _ _ _ hρ =
        (PrimeSpectrum.basicOpen (algebraMap z.T.extension.Ring z.L
          (z.liftV.toRingHom h * z.liftU.toRingHom g *
            algebraMap z.R z.T.extension.Ring s)) :
          (Spec (CommRingCat.of z.L)).Opens)) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      letI := alg_b
      letI := algKU
      letI := algLV
      letI := algRU
      letI := algRV
      exact ∃ (Tistar : AffineLCIChartPresentation z.D
          (B := Γ(B.W, B.i ⁻¹ᵁ W_B)) hWS.fromSpec)
        (resT : z.T.extension.Hom Tistar.extension)
        (liftUstar : Ustar.extension.Hom Tistar.extension)
        (liftVstar : Vstar.extension.Hom Tistar.extension),
        Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
            z.T.source = Tistar.source ∧
          Spec.map (CommRingCat.ofHom resT.toRingHom) ≫ z.T.ambient =
            Tistar.ambient ∧
          (∀ y : z.U.extension.Ring, resT.toRingHom (z.liftU.toRingHom y) =
            liftUstar.toRingHom (resU.toRingHom y)) ∧
          (∀ y : z.V.extension.Ring, resT.toRingHom (z.liftV.toRingHom y) =
            liftVstar.toRingHom (resV.toRingHom y)) := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  letI := alg_b
  letI := hsAway
  letI := algKU
  letI := algLV
  letI := algRU
  letI := algRV
  letI := towerU
  letI := towerV
  letI : IsOpenImmersion hWS.fromSpec := hWS.isOpenImmersion_fromSpec
  letI := hρ
  obtain ⟨Tistar, resT, hσL, hσTamb, hunitT⟩ :=
    commonRefinement_present_restrict z.D z.T s hb_spec hcommR
      (z.liftV.toRingHom h * z.liftU.toRingHom g * algebraMap z.R z.T.extension.Ring s)
      ⟨z.liftV.toRingHom h * z.liftU.toRingHom g, mul_comm _ _⟩ hrange
  rw [map_mul, map_mul] at hunitT
  have hunitU : IsUnit (resT.toRingHom (z.liftU.toRingHom g)) :=
    ((Commute.all _ _).isUnit_mul_iff.mp ((Commute.all _ _).isUnit_mul_iff.mp hunitT).1).2
  have hunitV : IsUnit (resT.toRingHom (z.liftV.toRingHom h)) :=
    ((Commute.all _ _).isUnit_mul_iff.mp ((Commute.all _ _).isUnit_mul_iff.mp hunitT).1).1
  obtain ⟨liftUstar, hliftU⟩ := exists_extensionHom_lift_of_localization hKL z.liftU resU
    resT s g hgAway hunitU
  obtain ⟨liftVstar, hliftV⟩ := exists_extensionHom_lift_of_localization
    (fun k => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) z.liftV resV
    resT s h hhAway hunitV
  exact ⟨Tistar, resT, liftUstar, liftVstar, hσL, hσTamb, hliftU, hliftV⟩


/-- Restrict one affine local comparison datum to the shared presentations: the
change-of-ring algebras and towers, resU, resV, the restricted T presentation, resT,
the restricted lifts, and all Spec triangles, hKL, and lift compatibilities. -/
private theorem commonRefinement_restrict_datum
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {W_S : S.Opens} (hWS : IsAffineOpen W_S)
    {W_A : A.P.Opens} (hWA : IsAffineOpen W_A)
    {W_B : B.P.Opens} (hWB : IsAffineOpen W_B)
    [Algebra Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A)] [Algebra Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [Algebra Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [IsScalarTower Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [Algebra.Etale Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)]
    [IsClosedImmersion A.i] [IsClosedImmersion B.i]
    (Ustar : AffineLCIChartPresentation A (B := Γ(A.W, A.i ⁻¹ᵁ W_A)) hWS.fromSpec)
    (Vstar : AffineLCIChartPresentation B (B := Γ(B.W, B.i ⁻¹ᵁ W_B)) hWS.fromSpec)
    (hrstar : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source =
      Vstar.source ≫ r)
    (hUstar_src : Ustar.source = (hWA.preimage A.i).fromSpec)
    (hVstar_src : Vstar.source = (hWB.preimage B.i).fromSpec)
    (hUstar_amb : ∃ e : Γ(A.P, W_A) ≃+* Ustar.extension.Ring,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWA.fromSpec = Ustar.ambient)
    (hVstar_amb : ∃ e : Γ(B.P, W_B) ≃+* Vstar.extension.Ring,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hWB.fromSpec = Vstar.ambient)
    (s₁ : by
      letI := z.commRingR
      letI := z.baseOpen
      exact Γ(S, z.base.opensRange)) (hs₁ : S.basicOpen s₁ = W_S)
    (a₁ : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.algebraRK
      letI := z.U.ambientOpen
      exact Γ(A.P, z.U.ambient.opensRange)) (ha₁ : A.P.basicOpen a₁ = W_A)
    (b₁ : by
      letI := z.commRingR
      letI := z.commRingL
      letI := z.algebraRL
      letI := z.V.ambientOpen
      exact Γ(B.P, z.V.ambient.opensRange)) (hb₁ : B.P.basicOpen b₁ = W_B) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      letI := z.U.ambientOpen
      letI := z.V.ambientOpen
      exact ∃ (algZR : Algebra z.R Γ(S, W_S))
        (algZK : Algebra z.K Γ(A.W, A.i ⁻¹ᵁ W_A))
        (algZL : Algebra z.L Γ(B.W, B.i ⁻¹ᵁ W_B))
        (algZRK : Algebra z.R Γ(A.W, A.i ⁻¹ᵁ W_A))
        (algZRL : Algebra z.R Γ(B.W, B.i ⁻¹ᵁ W_B))
        (towerZK : by
          letI := algZRK
          exact IsScalarTower z.R Γ(S, W_S) Γ(A.W, A.i ⁻¹ᵁ W_A))
        (towerZL : by
          letI := algZRL
          exact IsScalarTower z.R Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B)),
        by
          letI := algZR
          letI := algZK
          letI := algZL
          letI := algZRK
          letI := algZRL
          letI := towerZK
          letI := towerZL
          exact ∃ (resU : z.U.extension.Hom Ustar.extension)
            (resV : z.V.extension.Hom Vstar.extension)
            (Tistar : AffineLCIChartPresentation z.D
              (B := Γ(B.W, B.i ⁻¹ᵁ W_B)) hWS.fromSpec)
            (resT : z.T.extension.Hom Tistar.extension)
            (liftUstar : Ustar.extension.Hom Tistar.extension)
            (liftVstar : Vstar.extension.Hom Tistar.extension),
            Spec.map (CommRingCat.ofHom (algebraMap z.R Γ(S, W_S))) ≫ z.base =
                hWS.fromSpec ∧
              Spec.map (CommRingCat.ofHom (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ W_A))) ≫
                z.U.source = Ustar.source ∧
              Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
                z.T.source = Tistar.source ∧
              Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
                z.V.source = Vstar.source ∧
              Spec.map (CommRingCat.ofHom resU.toRingHom) ≫ z.U.ambient =
                Ustar.ambient ∧
              Spec.map (CommRingCat.ofHom resT.toRingHom) ≫ z.T.ambient =
                Tistar.ambient ∧
              Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ z.V.ambient =
                Vstar.ambient ∧
              (∀ k : z.K, algebraMap z.L Γ(B.W, B.i ⁻¹ᵁ W_B) (algebraMap z.K z.L k) =
                algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B)
                  (algebraMap z.K Γ(A.W, A.i ⁻¹ᵁ W_A) k)) ∧
              (∀ y : z.U.extension.Ring, resT.toRingHom (z.liftU.toRingHom y) =
                liftUstar.toRingHom (resU.toRingHom y)) ∧
              (∀ y : z.V.extension.Ring, resT.toRingHom (z.liftV.toRingHom y) =
                liftVstar.toRingHom (resV.toRingHom y)) := by
  obtain ⟨alg_b, algKU, algLV, algRU, algRV, towerU, towerV, s, g, h, resU, resV,
    hsAway, hb_spec, hgAway, hhAway, hσK, hσUamb, hσVsrc, hσVamb, hKL, hcommR⟩ :=
    commonRefinement_restrict_datum_uv r hr z hWS hWA hWB Ustar Vstar hrstar hUstar_src
      hVstar_src hUstar_amb hVstar_amb s₁ hs₁ a₁ ha₁ b₁ hb₁
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  letI := alg_b
  letI := hsAway
  letI := algKU
  letI := algLV
  letI := algRU
  letI := algRV
  letI := towerU
  letI := towerV
  obtain ⟨hρ, hrange⟩ := commonRefinement_source_range r hr z Ustar Vstar resU resV
    hσVsrc hσVamb g h s hgAway hhAway hsAway hKL
  obtain ⟨Tistar, resT, liftUstar, liftVstar, hσL, hσTamb, hliftU, hliftV⟩ :=
    commonRefinement_restrict_datum_T r hr z hWS hWA hWB Ustar Vstar
      alg_b algKU algLV algRU algRV towerU towerV s hsAway hb_spec g h resU resV
      hgAway hhAway hσVsrc hσVamb hKL hcommR hρ hrange
  exact ⟨alg_b, algKU, algLV, algRU, algRV, towerU, towerV, resU, resV, Tistar, resT,
    liftUstar, liftVstar, hb_spec, hσK, hσL, hσVsrc, hσUamb, hσTamb, hσVamb, hKL,
    hliftU, hliftV⟩


/-- Two affine local comparison data have a common refinement near each point of their
overlap, with separate restrictions of the original lifts and a common target presentation. -/
private theorem commonRefinementDatum
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x₁ x₂ : B.W}
    (z₁ : ChartComparisonAffineLocalData A B r hr x₁)
    (z₂ : ChartComparisonAffineLocalData A B r hr x₂)
    {V' : B.W.Opens} (hV' : IsAffineOpen V')
    (hle₁ : by
      letI := z₁.commRingR
      letI := z₁.commRingK
      letI := z₁.commRingL
      letI := z₁.algebraRK
      letI := z₁.algebraRL
      letI := z₁.algebraKL
      letI := z₁.scalarTower
      letI := z₁.etaleKL
      letI := z₁.baseOpen
      letI := z₁.V_sourceOpen
      letI := z₁.etaleS
      exact V' ≤ z₁.V.source.opensRange)
    (hle₂ : by
      letI := z₂.commRingR
      letI := z₂.commRingK
      letI := z₂.commRingL
      letI := z₂.algebraRK
      letI := z₂.algebraRL
      letI := z₂.algebraKL
      letI := z₂.scalarTower
      letI := z₂.etaleKL
      letI := z₂.baseOpen
      letI := z₂.V_sourceOpen
      letI := z₂.etaleS
      exact V' ≤ z₂.V.source.opensRange)
    {y : B.W} (hy : y ∈ V') :
    ∃ (V'' : B.W.Opens) (hV'' : IsAffineOpen V'') (_hy'' : y ∈ V'') (hV''le : V'' ≤ V'),
      Nonempty (CommonRefinementData r hr z₁ z₂ hV'' (hV''le.trans hle₁) (hV''le.trans hle₂)) := by
  obtain ⟨W_S, s₁, s₂, W_A, a₁, a₂, W_B, b₁, b₂, V'', hs₁, hs₂, ha₁, ha₂, hb₁, hb₂,
    hyWS, hyWA, hyWB, hyV'', hV''eq, hWAle, hWBle, hV''le⟩ :=
    exists_common_principal_neighbourhoods r hr z₁ z₂ hV' hle₁ hle₂ hy
  letI := z₁.commRingR
  letI := z₁.commRingK
  letI := z₁.commRingL
  letI := z₁.algebraRK
  letI := z₁.algebraRL
  letI := z₁.algebraKL
  letI := z₁.scalarTower
  letI := z₁.etaleKL
  letI := z₁.baseOpen
  letI := z₁.V_sourceOpen
  letI := z₁.etaleS
  letI := z₁.U.ambientOpen
  letI := z₁.V.ambientOpen
  letI := z₂.commRingR
  letI := z₂.commRingK
  letI := z₂.commRingL
  letI := z₂.algebraRK
  letI := z₂.algebraRL
  letI := z₂.algebraKL
  letI := z₂.scalarTower
  letI := z₂.etaleKL
  letI := z₂.baseOpen
  letI := z₂.V_sourceOpen
  letI := z₂.etaleS
  letI := z₂.U.ambientOpen
  letI := z₂.V.ambientOpen
  have hWS : IsAffineOpen W_S := by
    rw [← hs₁]
    exact (isAffineOpen_opensRange z₁.base).basicOpen s₁
  have hWA : IsAffineOpen W_A := by
    rw [← ha₁]
    exact (isAffineOpen_opensRange z₁.U.ambient).basicOpen a₁
  have hWB : IsAffineOpen W_B := by
    rw [← hb₁]
    exact (isAffineOpen_opensRange z₁.V.ambient).basicOpen b₁
  letI : IsClosedImmersion A.i := A.regular.1
  letI : IsClosedImmersion B.i := B.regular.1
  obtain ⟨algRK, algRL, algKL, towerStar, hetaleStar, Ustar, Vstar, hrstar, hUstar_src,
    hVstar_src, hUstar_amb, hVstar_amb⟩ :=
    exists_common_affine_presentations r hr hWS hWA hWAle hWB hWBle (by
      rw [← hV''eq]
      exact (le_inf_iff.mp hV''le).2)
  letI := algRK
  letI := algRL
  letI := algKL
  letI := towerStar
  letI := hetaleStar
  obtain ⟨algZR1, algZK1, algZL1, algZRK1, algZRL1, towerZK1, towerZL1, resU1, resV1,
    T1star, resT1, liftU1s, liftV1s, hσR1, hσK1, hσL1, hσVsrc1, hσUamb1, hσTamb1, hσVamb1,
    hKL1, hliftU1, hliftV1⟩ :=
    commonRefinement_restrict_datum r hr z₁ hWS hWA hWB Ustar Vstar hrstar hUstar_src
      hVstar_src hUstar_amb hVstar_amb s₁ hs₁ a₁ ha₁ b₁ hb₁
  obtain ⟨algZR2, algZK2, algZL2, algZRK2, algZRL2, towerZK2, towerZL2, resU2, resV2,
    T2star, resT2, liftU2s, liftV2s, hσR2, hσK2, hσL2, hσVsrc2, hσUamb2, hσTamb2, hσVamb2,
    hKL2, hliftU2, hliftV2⟩ :=
    commonRefinement_restrict_datum r hr z₂ hWS hWA hWB Ustar Vstar hrstar hUstar_src
      hVstar_src hUstar_amb hVstar_amb s₂ hs₂ a₂ ha₂ b₂ hb₂
  have hsrc1 : T1star.source ≫ z₁.s = Vstar.source := by
    rw [← hσL1, Category.assoc, z₁.hv, hσVsrc1]
  have hsrc2 : T2star.source ≫ z₂.s = Vstar.source := by
    rw [← hσL2, Category.assoc, z₂.hv, hσVsrc2]
  have hid : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B))) =
      𝟙 (Spec (CommRingCat.of Γ(B.W, B.i ⁻¹ᵁ W_B))) := by
    simp [Algebra.algebraMap_self]
  letI : Algebra Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B) := Algebra.id _
  letI : IsScalarTower Γ(S, W_S) Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B) :=
    IsScalarTower.of_algebraMap_eq fun x => by simp
  obtain ⟨Dstar, Tstar, t₁, t₂, ht₁, ht₂, hvT1'raw, hvT2raw, ⟨liftT1star⟩, ⟨liftT2star⟩⟩ :=
    affineLCITestRefinement T1star T2star (by
      calc Spec.map (CommRingCat.ofHom
              (algebraMap Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫
            T1star.source ≫ z₁.D.e
          = (T1star.source ≫ z₁.s) ≫ B.e := by
            rw [hid, Category.id_comp, ← z₁.hs, ← Category.assoc]
        _ = Vstar.source ≫ B.e := by rw [hsrc1]
        _ = (T2star.source ≫ z₂.s) ≫ B.e := by rw [hsrc2]
        _ = T2star.source ≫ z₂.D.e := by
            rw [Category.assoc, z₂.hs])
  haveI : Etale (t₁ ≫ z₁.D.e) := by
    rw [ht₁]
    exact Dstar.etale
  haveI : Etale z₁.D.e := z₁.D.etale
  haveI : Etale t₁ := Stacks.AlgebraicGeometry.Etale.of_comp_right t₁ z₁.D.e
  haveI : Etale (t₂ ≫ z₂.D.e) := by
    rw [ht₂]
    exact Dstar.etale
  haveI : Etale z₂.D.e := z₂.D.etale
  haveI : Etale t₂ := Stacks.AlgebraicGeometry.Etale.of_comp_right t₂ z₂.D.e
  haveI : Etale z₁.s := z₁.etaleS
  have hvT1 : Tstar.source ≫ t₁ = T1star.source := by
    have htmp := hvT1'raw
    rw [hid, Category.id_comp] at htmp
    exact htmp.symm
  have hvT2 : Tstar.source ≫ t₂ = T2star.source := hvT2raw.symm
  have hvT2' : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ T2star.source =
      Tstar.source ≫ t₂ := by
    rw [hid, Category.id_comp]
    exact hvT2raw
  have hsstar : (t₁ ≫ z₁.s) ≫ B.e = Dstar.e := by
    rw [Category.assoc, z₁.hs, ht₁]
  have hvstar : Tstar.source ≫ (t₁ ≫ z₁.s) = Vstar.source := by
    rw [← Category.assoc, hvT1, hsrc1]
  have hvU1 : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source =
      T1star.source ≫ (z₁.s ≫ r) := by
    rw [hrstar, ← Category.assoc, hsrc1]
  have hvV1 : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Vstar.source =
      T1star.source ≫ z₁.s := by
    rw [hid, Category.id_comp, hsrc1]
  have hvU2 : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(A.W, A.i ⁻¹ᵁ W_A) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Ustar.source =
      T2star.source ≫ (z₂.s ≫ r) := by
    rw [hrstar, ← Category.assoc, hsrc2]
  have hvV2 : Spec.map (CommRingCat.ofHom
        (algebraMap Γ(B.W, B.i ⁻¹ᵁ W_B) Γ(B.W, B.i ⁻¹ᵁ W_B))) ≫ Vstar.source =
      T2star.source ≫ z₂.s := by
    rw [hid, Category.id_comp, hsrc2]
  refine ⟨B.i ⁻¹ᵁ W_B, hWB.preimage B.i, ?_, ?_, ⟨{
    Rstar := Γ(S, W_S)
    commRingRstar := inferInstance
    Kstar := Γ(A.W, A.i ⁻¹ᵁ W_A)
    commRingKstar := inferInstance
    algebraRstarKstar := algRK
    algebraRstarLstar := algRL
    algebraKstarLstar := algKL
    scalarTowerStar := towerStar
    etaleStar := hetaleStar
    algebraZ1R := algZR1
    algebraZ1K := algZK1
    algebraZ1L := algZL1
    algebraZ1RKstar := algZRK1
    algebraZ1RLstar := algZRL1
    scalarTowerZ1K := towerZK1
    scalarTowerZ1L := towerZL1
    algebraZ2R := algZR2
    algebraZ2K := algZK2
    algebraZ2L := algZL2
    algebraZ2RKstar := algZRK2
    algebraZ2RLstar := algZRL2
    scalarTowerZ2K := towerZK2
    scalarTowerZ2L := towerZL2
    baseStar := hWS.fromSpec
    baseStarOpen := hWS.isOpenImmersion_fromSpec
    Ustar := Ustar
    Vstar := Vstar
    Dstar := Dstar
    Tstar := Tstar
    sstar := t₁ ≫ z₁.s
    etaleSstar := inferInstance
    hsstar := hsstar
    hvstar := hvstar
    hrstar := hrstar
    liftUstar := liftT1star.comp liftU1s
    liftVstar := liftT1star.comp liftV1s
    hvB := hVstar_src
    T1star := T1star
    t₁ := t₁
    etaleT1 := inferInstance
    ht₁ := ht₁
    hvT1 := hvT1
    hvU1 := hvU1
    hvV1 := hvV1
    hvT1' := hvT1'raw
    liftU1star := liftU1s
    liftV1star := liftV1s
    liftT1star := liftT1star
    resU1 := resU1
    resT1 := resT1
    resV1 := resV1
    hσR1 := hσR1
    hσK1 := hσK1
    hσL1 := hσL1
    hσVsrc1 := hσVsrc1
    hσUamb1 := hσUamb1
    hσTamb1 := hσTamb1
    hσVamb1 := hσVamb1
    hKL1 := hKL1
    hliftU1 := hliftU1
    hliftV1 := hliftV1
    T2star := T2star
    t₂ := t₂
    etaleT2 := inferInstance
    ht₂ := ht₂
    hvT2 := hvT2
    hvU2 := hvU2
    hvV2 := hvV2
    hvT2' := hvT2'
    liftU2star := liftU2s
    liftV2star := liftV2s
    liftT2star := liftT2star
    resU2 := resU2
    resT2 := resT2
    resV2 := resV2
    hσR2 := hσR2
    hσK2 := hσK2
    hσL2 := hσL2
    hσVsrc2 := hσVsrc2
    hσUamb2 := hσUamb2
    hσTamb2 := hσTamb2
    hσVamb2 := hσVamb2
    hKL2 := hKL2
    hliftU2 := hliftU2
    hliftV2 := hliftV2 }⟩⟩
  · rw [← hV''eq]
    exact hyV''
  · rw [← hV''eq]
    exact (le_inf_iff.mp hV''le).1

/-- The inclusion of an open `V'` into the range of an open immersion `g`, composed
with the inverse of `g`'s range iso, as a map `↑V' ⟶ X`. -/
private noncomputable def inclSpecMapOfSource
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (hV'le : V' ≤ g.opensRange) :
    (↑V' : Scheme.{u}) ⟶ X := by
  have hpre : V'.ι ⁻¹ᵁ g.opensRange = ⊤ := by
    ext ξ
    constructor
    · intro _
      trivial
    · intro _
      exact hV'le ξ.2
  have eRange : Set.range ⇑V'.ι =
      Set.range ⇑((V'.ι ⁻¹ᵁ g.opensRange).ι ≫ V'.ι) := by
    rw [hpre]
    simp [Scheme.Opens.ι_apply, Set.range_comp]
  exact ((IsOpenImmersion.isoOfRangeEq V'.ι
      ((V'.ι ⁻¹ᵁ g.opensRange).ι ≫ V'.ι) eRange).hom ≫
      (V'.ι ∣_ g.opensRange)) ≫ g.isoOpensRange.inv

/-- The general inclusion map composed with `g` is `V'.ι`. -/
private theorem inclSpecMapOfSource_comp
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (hV'le : V' ≤ g.opensRange) :
    inclSpecMapOfSource g hV'le ≫ g = V'.ι := by
  have hpre : V'.ι ⁻¹ᵁ g.opensRange = ⊤ := by
    ext ξ
    constructor
    · intro _
      trivial
    · intro _
      exact hV'le ξ.2
  have eRange : Set.range ⇑V'.ι =
      Set.range ⇑((V'.ι ⁻¹ᵁ g.opensRange).ι ≫ V'.ι) := by
    rw [hpre]
    simp [Scheme.Opens.ι_apply, Set.range_comp]
  unfold inclSpecMapOfSource
  simp only [Category.assoc]
  rw [Scheme.Hom.isoOpensRange_inv_comp]
  show ((IsOpenImmersion.isoOfRangeEq V'.ι
      ((V'.ι ⁻¹ᵁ g.opensRange).ι ≫ V'.ι) eRange).hom ≫
      (V'.ι ∣_ g.opensRange)) ≫ g.opensRange.ι = V'.ι
  rw [Category.assoc, morphismRestrict_ι,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- The inclusion of an open `V'` into the source range of a datum, composed with
the inverse of the source iso, as a map `↑V' ⟶ Spec L`. -/
private noncomputable def chartComparisonInclSpecMap
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact (↑V' : Scheme.{u}) ⟶ Spec (CommRingCat.of z.L) := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  let U : B.W.Opens := z.V.source.opensRange
  have hpre : V'.ι ⁻¹ᵁ U = ⊤ := by
    ext ξ
    constructor
    · intro _
      trivial
    · intro _
      exact hV'le ξ.2
  have eRange : Set.range ⇑V'.ι = Set.range ⇑((V'.ι ⁻¹ᵁ U).ι ≫ V'.ι) := by
    rw [hpre]
    simp [Scheme.Opens.ι_apply, Set.range_comp]
  exact ((IsOpenImmersion.isoOfRangeEq V'.ι ((V'.ι ⁻¹ᵁ U).ι ≫ V'.ι) eRange).hom ≫
      (V'.ι ∣_ U)) ≫ z.V.source.isoOpensRange.inv

/-- The inclusion map composed with the source map is `V'.ι`. -/
private theorem chartComparisonInclSpecMap_comp
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact chartComparisonInclSpecMap r hr z hV'le ≫ z.V.source = V'.ι := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  let U : B.W.Opens := z.V.source.opensRange
  have hpre : V'.ι ⁻¹ᵁ U = ⊤ := by
    ext ξ
    constructor
    · intro _
      trivial
    · intro _
      exact hV'le ξ.2
  have eRange : Set.range ⇑V'.ι = Set.range ⇑((V'.ι ⁻¹ᵁ U).ι ≫ V'.ι) := by
    rw [hpre]
    simp [Scheme.Opens.ι_apply, Set.range_comp]
  unfold chartComparisonInclSpecMap
  simp only [Category.assoc]
  rw [Scheme.Hom.isoOpensRange_inv_comp]
  show ((IsOpenImmersion.isoOfRangeEq V'.ι ((V'.ι ⁻¹ᵁ U).ι ≫ V'.ι) eRange).hom ≫
      (V'.ι ∣_ U)) ≫ U.ι = V'.ι
  rw [Category.assoc, morphismRestrict_ι,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- Transport of an over-sheaf along a datum source factorisation to the pullback
on `Spec L`. -/
private noncomputable def chartComparisonSourceIso
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange)
    (P : B.W.Modules) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact P.over V' ≅ (Scheme.Modules.overEquiv V').inverse.obj
        ((Scheme.Modules.pullback (chartComparisonInclSpecMap r hr z hV'le)).obj
          ((Scheme.Modules.pullback z.V.source).obj P)) := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  exact chartComparisonSourceIsoOfSource z.V.source
    ⟨chartComparisonInclSpecMap r hr z hV'le,
      chartComparisonInclSpecMap_comp r hr z hV'le⟩ P

/-- The datum source transport is the general source transport at its source map. -/
private theorem chartComparisonSourceIso_eq_ofSource
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange)
    (P : B.W.Modules) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact chartComparisonSourceIso r hr z hV'le P =
        chartComparisonSourceIsoOfSource z.V.source
          ⟨chartComparisonInclSpecMap r hr z hV'le,
            chartComparisonInclSpecMap_comp r hr z hV'le⟩ P := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  rfl

/-- Image of `Scheme.Modules.overIso` under the over-equivalence functor. -/
private theorem overEquiv_mapIso_chartComparisonOverIso
    {X : Scheme.{u}} (U : X.Opens) (P : X.Modules) :
    (Scheme.Modules.overEquiv U).functor.mapIso (Scheme.Modules.overIso P U) =
      (Scheme.Modules.overEquiv U).counitIso.app ((Scheme.Modules.restrictFunctor U.ι).obj P) ≪≫
        ((Scheme.Modules.overFunctorEquiv U).app P).symm := by
  apply Iso.ext
  simp only [Scheme.Modules.overIso, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Equivalence.fun_inv_map, Equivalence.counit, Equivalence.counitInv,
    Functor.comp_obj, Iso.app_hom, Iso.app_inv, Category.assoc]
  have hR : (Scheme.Modules.overEquiv U).counitIso.inv.app
        ((Scheme.Modules.overEquiv U).functor.obj (P.over U)) ≫
      (Scheme.Modules.overEquiv U).functor.map
        ((Scheme.Modules.overEquiv U).unitIso.inv.app (P.over U)) = 𝟙 _ := by
    have hIso : (Scheme.Modules.overEquiv U).functor.mapIso
          ((Scheme.Modules.overEquiv U).unitIso.app (P.over U)) ≪≫
        (Scheme.Modules.overEquiv U).counitIso.app
          ((Scheme.Modules.overEquiv U).functor.obj (P.over U)) = Iso.refl _ :=
      Iso.ext ((Scheme.Modules.overEquiv U).functor_unitIso_comp (P.over U))
    simpa using congrArg Iso.inv hIso
  change (Scheme.Modules.overEquiv U).counitIso.hom.app ((Scheme.Modules.restrictFunctor U.ι).obj P) ≫
      ((Scheme.Modules.overFunctorEquiv U).app P).inv ≫
      (Scheme.Modules.overEquiv U).counitIso.inv.app
        ((Scheme.Modules.overEquiv U).functor.obj (P.over U)) ≫
      (Scheme.Modules.overEquiv U).functor.map
        ((Scheme.Modules.overEquiv U).unitIso.inv.app (P.over U)) = _
  rw [hR]
  change (Scheme.Modules.overEquiv U).counitIso.hom.app ((Scheme.Modules.restrictFunctor U.ι).obj P) ≫
      ((Scheme.Modules.overFunctorEquiv U).app P).inv ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- `PhiOfDatum` is the source transport of `ThetaOfDatum` along `isoOpensRange.inv`. -/
private theorem phiOfDatum_hom_eq_sourceTransport
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      let U : B.W.Opens := z.V.source.opensRange
      let M : B.W.Modules := (Scheme.Modules.pullback r).obj Line[A]
      let N : B.W.Modules := Line[B]
      let e := z.V.source.isoOpensRange
      exact (chartComparisonAffinePhiOfDatum r hr z).hom =
        (chartComparisonSourceIsoOfSource z.V.source
            ⟨e.inv, Scheme.Hom.isoOpensRange_inv_comp z.V.source⟩ M).hom ≫
          (Scheme.Modules.overEquiv U).inverse.map
            ((Scheme.Modules.pullback e.inv).map
              (chartComparisonAffineThetaOfDatum r hr z).hom) ≫
          (chartComparisonSourceIsoOfSource z.V.source
            ⟨e.inv, Scheme.Hom.isoOpensRange_inv_comp z.V.source⟩ N).inv := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  intro U M N e
  let hι : e.inv ≫ z.V.source = U.ι := Scheme.Hom.isoOpensRange_inv_comp z.V.source
  let Θ := chartComparisonAffineThetaOfDatum r hr z
  let Θι : (Scheme.Modules.pullback U.ι).obj M ≅ (Scheme.Modules.pullback U.ι).obj N :=
    ((Scheme.Modules.pullbackCongr hι).app M).symm ≪≫
    ((Scheme.Modules.pullbackComp e.inv z.V.source).app M).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso Θ ≪≫
    (Scheme.Modules.pullbackComp e.inv z.V.source).app N ≪≫
    (Scheme.Modules.pullbackCongr hι).app N
  let ηι := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let Θrestrict : (Scheme.Modules.restrictFunctor U.ι).obj M ≅
      (Scheme.Modules.restrictFunctor U.ι).obj N :=
    (ηι.app M) ≪≫ Θι ≪≫ (ηι.app N).symm
  let overIsoM : (Scheme.Modules.overEquiv U).inverse.obj
        ((Scheme.Modules.restrictFunctor U.ι).obj M) ≅ M.over U :=
    (Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app _).symm
  let overIsoN : (Scheme.Modules.overEquiv U).inverse.obj
        ((Scheme.Modules.restrictFunctor U.ι).obj N) ≅ N.over U :=
    (Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app N).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app _).symm
  have hPhi : chartComparisonAffinePhiOfDatum r hr z =
      overIsoM.symm ≪≫ (Scheme.Modules.overEquiv U).inverse.mapIso Θrestrict ≪≫ overIsoN := by
    rfl
  let prefixM := (Scheme.Modules.pullbackCongr hι.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp e.inv z.V.source).app M).symm
  let prefixN := (Scheme.Modules.pullbackCongr hι.symm).app N ≪≫
    ((Scheme.Modules.pullbackComp e.inv z.V.source).app N).symm
  have hΘ : Θι.hom =
      prefixM.hom ≫ (Scheme.Modules.pullback e.inv).map Θ.hom ≫ prefixN.inv := by
    dsimp only [Θι, prefixM, prefixN]
    rfl
  have hSrc :
      (chartComparisonSourceIsoOfSource z.V.source ⟨e.inv, hι⟩ M).hom ≫
          (Scheme.Modules.overEquiv U).inverse.map
            ((Scheme.Modules.pullback e.inv).map Θ.hom) ≫
          (chartComparisonSourceIsoOfSource z.V.source ⟨e.inv, hι⟩ N).inv =
        overIsoM.inv ≫
          (Scheme.Modules.overEquiv U).inverse.map (ηι.hom.app M) ≫
          (Scheme.Modules.overEquiv U).inverse.map prefixM.hom ≫
          (Scheme.Modules.overEquiv U).inverse.map
            ((Scheme.Modules.pullback e.inv).map Θ.hom) ≫
          (Scheme.Modules.overEquiv U).inverse.map prefixN.inv ≫
          (Scheme.Modules.overEquiv U).inverse.map (ηι.inv.app N) ≫
          overIsoN.hom := by
    simp only [chartComparisonSourceIsoOfSource_eq, Scheme.Modules.overIso, prefixM, prefixN,
      ηι, overIsoM, overIsoN, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    rfl
  rw [hPhi, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [show Θrestrict.hom = ηι.hom.app M ≫ Θι.hom ≫ ηι.inv.app N from by
    dsimp only [Θrestrict, ηι]; rfl]
  rw [hΘ]
  simp only [Functor.map_comp]
  exact hSrc.symm

/-- Morphism-level form of `phiOfDatum_over_affine`: the restriction of
`PhiOfDatum` along the inclusion of an affine open, as a morphism over that open,
is the pullback of `ThetaOfDatum` along the factorisation through the source map,
transported along the canonical identifications. -/
private theorem phiOfDatum_overMap_eq_aux
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV' : IsAffineOpen V') (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      let σ' : (↑V' : Scheme.{u}) ⟶ Spec (CommRingCat.of z.L) :=
        chartComparisonInclSpecMap r hr z hV'le
      have hσ' : σ' ≫ z.V.source = V'.ι :=
        chartComparisonInclSpecMap_comp r hr z hV'le
      let M : B.W.Modules := (Scheme.Modules.pullback r).obj Line[A]
      let N : B.W.Modules := Line[B]
      exact (SheafOfModules.overMap B.W.ringCatSheaf (homOfLE hV'le)).map
            (chartComparisonAffinePhiOfDatum r hr z).hom =
          (chartComparisonSourceIso r hr z hV'le M).hom ≫
            (Scheme.Modules.overEquiv V').inverse.map
              ((Scheme.Modules.pullback σ').map
                (chartComparisonAffineThetaOfDatum r hr z).hom) ≫
            (chartComparisonSourceIso r hr z hV'le N).inv := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  intro σ' hσ' M N
  have hphi := congrArg
    (fun φ => (SheafOfModules.overMap B.W.ringCatSheaf (homOfLE hV'le)).map φ)
    (phiOfDatum_hom_eq_sourceTransport r hr z)
  have step2 := overMap_homOfLE_sourceTransport z.V.source hV'le σ' hσ'
    (chartComparisonAffineThetaOfDatum r hr z)
  have step12 := hphi.trans step2
  rw [chartComparisonSourceIso_eq_ofSource r hr z hV'le M,
    chartComparisonSourceIso_eq_ofSource r hr z hV'le N]
  with_reducible exact step12

/-- MISSING FACT (transport): restriction of `PhiOfDatum` to an affine open of its source range is the pullback
of `ThetaOfDatum` along the factorisation through the source map, transported along
the canonical identifications. -/
private theorem phiOfDatum_over_affine
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV' : IsAffineOpen V') (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      let σ' : (↑V' : Scheme.{u}) ⟶ Spec (CommRingCat.of z.L) :=
        chartComparisonInclSpecMap r hr z hV'le
      have hσ' : σ' ≫ z.V.source = V'.ι :=
        chartComparisonInclSpecMap_comp r hr z hV'le
      let M : B.W.Modules := (Scheme.Modules.pullback r).obj Line[A]
      let N : B.W.Modules := Line[B]
      exact ∀ (W : B.W.Opens) (hW : W ≤ V')
          (m : M.val.obj (op W)),
          ConcreteCategory.hom
            ((chartComparisonAffinePhiOfDatum r hr z).hom.val.app
              (op (Over.mk (homOfLE (hW.trans hV'le))))) m =
          ConcreteCategory.hom
            (((chartComparisonSourceIso r hr z hV'le M).hom ≫
                (Scheme.Modules.overEquiv V').inverse.map
                  ((Scheme.Modules.pullback σ').map
                    (chartComparisonAffineThetaOfDatum r hr z).hom) ≫
              (chartComparisonSourceIso r hr z hV'le N).inv).val.app
              (op (Over.mk (homOfLE hW)))) m := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  intro σ' hσ' M N W hW m
  have hEq := phiOfDatum_overMap_eq_aux r hr z hV' hV'le
  have happ := congrArg (fun φ => φ.val.app (op (Over.mk (homOfLE hW))) m) hEq
  exact happ

set_option maxRecDepth 100000 in
/-- One side of the common refinement: the pullback of a datum's theta along its
inclusion map equals the pullback of the common refinement's theta ratio. -/
private theorem thetaPullback_eq_common
    {S C : Scheme.{u}} {f : C ⟶ S} {A B : LCICurveChart f}
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x : B.W}
    (z : ChartComparisonAffineLocalData A B r hr x)
    {V' : B.W.Opens} (hV' : IsAffineOpen V')
    (hV'le : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact V' ≤ z.V.source.opensRange)
    {Rstar Kstar : Type u} [CommRing Rstar] [CommRing Kstar]
    [Algebra Rstar Kstar] [Algebra Rstar Γ(B.W, V')] [Algebra Kstar Γ(B.W, V')]
    [IsScalarTower Rstar Kstar Γ(B.W, V')] [Algebra.Etale Kstar Γ(B.W, V')]
    [@Algebra z.R Rstar z.commRingR.toCommSemiring inferInstance]
    [@Algebra z.K Kstar z.commRingK.toCommSemiring inferInstance]
    [@Algebra z.L Γ(B.W, V') z.commRingL.toCommSemiring inferInstance]
    [@Algebra z.R Kstar z.commRingR.toCommSemiring inferInstance]
    [@Algebra z.R Γ(B.W, V') z.commRingR.toCommSemiring inferInstance]
    [IsScalarTower z.R Rstar Kstar] [IsScalarTower z.R Rstar Γ(B.W, V')]
    {baseStar : Spec (CommRingCat.of Rstar) ⟶ S} [IsOpenImmersion baseStar]
    (Ustar : AffineLCIChartPresentation A (B := Kstar) baseStar)
    (Vstar : AffineLCIChartPresentation B (B := Γ(B.W, V')) baseStar)
    (Dstar : LCICurveChart f)
    (Tstar : AffineLCIChartPresentation Dstar (B := Γ(B.W, V')) baseStar)
    (sstar : Dstar.W ⟶ B.W) [Etale sstar] (hsstar : sstar ≫ B.e = Dstar.e)
    (hvstar : Tstar.source ≫ sstar = Vstar.source)
    (hrstar : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
      Ustar.source = Vstar.source ≫ r)
    (liftUstar : Ustar.extension.Hom Tstar.extension)
    (liftVstar : Vstar.extension.Hom Tstar.extension)
    (hvB : Vstar.source = hV'.fromSpec)
    (hV'leW : by
      letI := Vstar.sourceOpen
      exact V' ≤ Vstar.source.opensRange)
    (Tistar : AffineLCIChartPresentation z.D (B := Γ(B.W, V')) baseStar)
    (ti : Dstar.W ⟶ z.D.W) [Etale ti] (hti : ti ≫ z.D.e = Dstar.e)
    (hvTi : Tstar.source ≫ ti = Tistar.source)
    (hvUi : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
      Ustar.source = Tistar.source ≫ (z.s ≫ r))
    (hvVi : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
        Vstar.source = Tistar.source ≫ z.s)
    (hvTi' : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
        Tistar.source = Tstar.source ≫ ti)
    (liftUistar : Ustar.extension.Hom Tistar.extension)
    (liftVistar : Vstar.extension.Hom Tistar.extension)
    (liftTistar : Tistar.extension.Hom Tstar.extension)
    (resU : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact z.U.extension.Hom Ustar.extension)
    (resT : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact z.T.extension.Hom Tistar.extension)
    (resV : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact z.V.extension.Hom Vstar.extension)
    (hσR : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom (algebraMap z.R Rstar)) ≫ z.base = baseStar)
    (hσK : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom (algebraMap z.K Kstar)) ≫ z.U.source =
        Ustar.source)
    (hσL : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, V'))) ≫ z.T.source =
        Tistar.source)
    (hσVsrc : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, V'))) ≫ z.V.source =
        Vstar.source)
    (hσUamb : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom resU.toRingHom) ≫ z.U.ambient =
        Ustar.ambient)
    (hσTamb : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom resT.toRingHom) ≫ z.T.ambient =
        Tistar.ambient)
    (hσVamb : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ z.V.ambient =
        Vstar.ambient)
    (hKL : ∀ k : z.K, by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact algebraMap z.L Γ(B.W, V') (algebraMap z.K z.L k) =
        algebraMap Kstar Γ(B.W, V') (algebraMap z.K Kstar k))
    (hliftU : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact ∀ y : z.U.extension.Ring,
        resT.toRingHom (z.liftU.toRingHom y) =
          liftUistar.toRingHom (resU.toRingHom y))
    (hliftV : by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      exact ∀ y : z.V.extension.Ring,
        resT.toRingHom (z.liftV.toRingHom y) =
          liftVistar.toRingHom (resV.toRingHom y)) :
    by
      letI := z.commRingR
      letI := z.commRingK
      letI := z.commRingL
      letI := z.algebraRK
      letI := z.algebraRL
      letI := z.algebraKL
      letI := z.scalarTower
      letI := z.etaleKL
      letI := z.baseOpen
      letI := z.V_sourceOpen
      letI := z.etaleS
      have hIdΓ : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
            Vstar.source = Vstar.source := by
        rw [Algebra.algebraMap_self]
        change Spec.map (𝟙 (CommRingCat.of Γ(B.W, V'))) ≫ Vstar.source = Vstar.source
        simp
      have hvUT : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
            Ustar.source = Tstar.source ≫ (sstar ≫ r) := by
        rw [← Category.assoc, hvstar, hrstar]
      have hvVT : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
            Vstar.source = Tstar.source ≫ sstar :=
        hIdΓ.trans hvstar.symm
      letI := Vstar.sourceOpen
      let M : B.W.Modules := (Scheme.Modules.pullback r).obj Line[A]
      let N : B.W.Modules := Line[B]
      exact (chartComparisonSourceIsoOfSource z.V.source
          ⟨inclSpecMapOfSource z.V.source hV'le,
            inclSpecMapOfSource_comp z.V.source hV'le⟩ M).hom ≫
          (Scheme.Modules.overEquiv V').inverse.map
            ((Scheme.Modules.pullback (inclSpecMapOfSource z.V.source hV'le)).map
              (chartComparisonAffineThetaOfDatum r hr z).hom) ≫
          (chartComparisonSourceIsoOfSource z.V.source
            ⟨inclSpecMapOfSource z.V.source hV'le,
              inclSpecMapOfSource_comp z.V.source hV'le⟩ N).inv =
        (chartComparisonSourceIsoOfSource Vstar.source
          ⟨inclSpecMapOfSource Vstar.source hV'leW,
            inclSpecMapOfSource_comp Vstar.source hV'leW⟩ M).hom ≫
          (Scheme.Modules.overEquiv V').inverse.map
            ((Scheme.Modules.pullback (inclSpecMapOfSource Vstar.source hV'leW)).map
              (((Scheme.Modules.pullbackCongr hrstar).app Line[A] ≪≫
                  ((Scheme.Modules.pullbackComp Vstar.source r).app Line[A]).symm).symm ≪≫
                affCompTheta Ustar Tstar (sstar ≫ r) hvUT liftUstar ≪≫
                (affCompTheta Vstar Tstar sstar hvVT liftVstar).symm ≪≫
                (Scheme.Modules.pullbackCongr hIdΓ).app Line[B]).hom) ≫
          (chartComparisonSourceIsoOfSource Vstar.source
            ⟨inclSpecMapOfSource Vstar.source hV'leW,
              inclSpecMapOfSource_comp Vstar.source hV'leW⟩ N).inv := by
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.V_sourceOpen
  letI := z.etaleS
  letI := Vstar.sourceOpen
  intro hIdΓ hvUT hvVT M N
  have hvZ : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source =
      z.T.source ≫ (z.s ≫ r) := by rw [← Category.assoc, z.hv, z.hr_source]
  have hIdZ : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source =
      z.V.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of z.L)) ≫ z.V.source = z.V.source
    simp
  have hvZV : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source =
      z.T.source ≫ z.s := hIdZ.trans z.hv.symm
  have hBCU := affCompTheta_baseChange z.U z.T Ustar Tistar (z.s ≫ r) hvZ hvUi
    (by rw [Category.assoc, hr]; exact z.hs)
    z.liftU liftUistar resU resT hσR hσK hσL hσUamb hσTamb hKL hliftU
  have hBCV := affCompTheta_baseChange z.V z.T Vstar Tistar z.s hvZV hvVi z.hs
    z.liftV liftVistar resV resT hσR hσVsrc hσL hσVamb hσTamb
    (fun k => by simp) hliftV
  have hv12U : Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫
        Ustar.source = Tstar.source ≫ (ti ≫ (z.s ≫ r)) := by
    rw [← Category.assoc Tstar.source ti (z.s ≫ r), hvTi]; exact hvUi
  have hv12V : Spec.map
        (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫ Vstar.source =
      Tstar.source ≫ (ti ≫ z.s) := by
    rw [← Category.assoc Tstar.source ti z.s, hvTi]; exact hvVi
  have hCompU := affCompTheta_comp Ustar Tistar Tstar (z.s ≫ r) ti hvUi hvTi' hv12U
    (by rw [Category.assoc, hr]; exact z.hs) hti
    liftUistar liftTistar
  have hCompV := affCompTheta_comp Vstar Tistar Tstar z.s ti hvVi hvTi' hv12V
    z.hs hti
    liftVistar liftTistar
  have hUstar : affCompTheta Ustar Tstar (sstar ≫ r) hvUT liftUstar =
      affCompTheta Ustar Tistar (z.s ≫ r) hvUi liftUistar ≪≫
        (Scheme.Modules.pullbackCongr (show Tistar.source =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
            Tistar.source from by
          rw [Algebra.algebraMap_self]
          change Tistar.source =
            Spec.map (𝟙 (CommRingCat.of Γ(B.W, V'))) ≫ Tistar.source
          simp)).app Line[z.D] ≪≫
        affCompTheta Tistar Tstar ti hvTi' liftTistar := by
    rw [← hCompU]
    exact (affCompTheta_irrel_r' Ustar Tstar (sstar ≫ r) (ti ≫ (z.s ≫ r)) hvUT hv12U
      liftUstar).trans
      (affCompTheta_lift_indep Ustar Tstar (ti ≫ (z.s ≫ r)) hv12U liftUstar
        (liftTistar.comp liftUistar))
  have hVstar : affCompTheta Vstar Tstar sstar hvVT liftVstar =
      affCompTheta Vstar Tistar z.s hvVi liftVistar ≪≫
        (Scheme.Modules.pullbackCongr (show Tistar.source =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫
            Tistar.source from by
          rw [Algebra.algebraMap_self]
          change Tistar.source =
            Spec.map (𝟙 (CommRingCat.of Γ(B.W, V'))) ≫ Tistar.source
          simp)).app Line[z.D] ≪≫
        affCompTheta Tistar Tstar ti hvTi' liftTistar := by
    rw [← hCompV]
    exact (affCompTheta_irrel_r' Vstar Tstar sstar (ti ≫ z.s) hvVT hv12V
      liftVstar).trans
      (affCompTheta_lift_indep Vstar Tstar (ti ≫ z.s) hv12V liftVstar
        (liftTistar.comp liftVistar))
  have hσeq : inclSpecMapOfSource Vstar.source hV'leW ≫
        Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, V'))) =
      inclSpecMapOfSource z.V.source hV'le := by
    rw [← cancel_mono z.V.source, Category.assoc, hσVsrc,
      inclSpecMapOfSource_comp, inclSpecMapOfSource_comp]
  have hTheta := thetaOfDatum_eq_affCompTheta r hr z
  refine sourceIsoOfSource_transport_eq' z.V.source Vstar.source
    (Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, V')))) hσVsrc
    (inclSpecMapOfSource Vstar.source hV'leW)
    (inclSpecMapOfSource_comp Vstar.source hV'leW)
    ⟨inclSpecMapOfSource z.V.source hV'le,
      inclSpecMapOfSource_comp z.V.source hV'le⟩ hσeq.symm _ _ _ _ ?_
  -- Remaining hΘ: Θ' equals the source-transport of Θ along Spec(L → Γ).
  let φ : Spec (CommRingCat.of Γ(B.W, V')) ⟶ Spec (CommRingCat.of z.L) :=
    Spec.map (CommRingCat.ofHom (algebraMap z.L Γ(B.W, V')))
  let wrapM := (Scheme.Modules.pullbackComp φ z.V.source).app M ≪≫
    (Scheme.Modules.pullbackCongr hσVsrc).app M
  let wrapN := (Scheme.Modules.pullbackComp φ z.V.source).app N ≪≫
    (Scheme.Modules.pullbackCongr hσVsrc).app N
  -- hΘ: expand both sides, cancel shared affCompTheta suffixes, then compare wrappers.
  rw [hTheta, hUstar, hVstar]
  refine (isoTransCancelSharedSuffix _ _ _ _ _ _).trans ?_
  rw [hBCU, hBCV]
  refine (isoTransCancelSharedSuffixBaseChange _ _ _ _ _ _ _).trans ?_
  rw [functorMapIsoTrans4 (Scheme.Modules.pullback φ)]
  have hbaU : φ ≫ (Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source) =
      Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫ Ustar.source := by
    rw [hrstar, ← hσVsrc, Category.assoc, ← z.hr_source]
  have hbaV : φ ≫ (Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫ Vstar.source := by
    rw [hIdZ, hIdΓ, hσVsrc]
  have hFront := pullbackFrontCoh φ z.V.source Vstar.source r
    (Spec.map (CommRingCat.ofHom (algebraMap Kstar Γ(B.W, V'))) ≫ Ustar.source)
    (Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source)
    hσVsrc hrstar z.hr_source hbaU Line[A]
  have hBack := pullbackBackCoh φ z.V.source Vstar.source
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(B.W, V') Γ(B.W, V'))) ≫ Vstar.source)
    (Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source)
    hσVsrc hIdΓ hIdZ hbaV Line[B]
  rw [hBack]
  rw [← Iso.trans_assoc (((Scheme.Modules.pullbackCongr hrstar).app Line[A] ≪≫
    ((Scheme.Modules.pullbackComp Vstar.source r).app Line[A]).symm).symm)]
  rw [hFront, Iso.trans_assoc]
  conv_rhs => rw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
  rw [← Functor.mapIso_symm]


/-- Independence of the affine normalized comparisons on overlaps: the comparison
transported from one datum and the comparison transported from another datum agree
on every common open of the target chart. -/
private theorem chartComparisonAffinePhiOfDatum_overlap
    {S C : Scheme.{u}} {f : C ⟶ S} (A B : LCICurveChart f)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) {x₁ x₂ : B.W}
    (z₁ : ChartComparisonAffineLocalData A B r hr x₁)
    (z₂ : ChartComparisonAffineLocalData A B r hr x₂)
    (V : B.W.Opens)
    (hi : by
      letI := z₁.commRingR
      letI := z₁.commRingK
      letI := z₁.commRingL
      letI := z₁.algebraRK
      letI := z₁.algebraRL
      letI := z₁.algebraKL
      letI := z₁.scalarTower
      letI := z₁.etaleKL
      letI := z₁.baseOpen
      letI := z₁.V_sourceOpen
      letI := z₁.etaleS
      exact V ≤ z₁.V.source.opensRange)
    (hj : by
      letI := z₂.commRingR
      letI := z₂.commRingK
      letI := z₂.commRingL
      letI := z₂.algebraRK
      letI := z₂.algebraRL
      letI := z₂.algebraKL
      letI := z₂.scalarTower
      letI := z₂.etaleKL
      letI := z₂.baseOpen
      letI := z₂.V_sourceOpen
      letI := z₂.etaleS
      exact V ≤ z₂.V.source.opensRange)
    (m : ((Scheme.Modules.pullback r).obj Line[A]).val.obj (op V)) :
    (ConcreteCategory.hom
      ((chartComparisonAffinePhiOfDatum r hr z₁).hom.val.app
        (op (Over.mk (homOfLE hi))))) m =
    (ConcreteCategory.hom
      ((chartComparisonAffinePhiOfDatum r hr z₂).hom.val.app
        (op (Over.mk (homOfLE hj))))) m := by
  classical
  letI := z₁.commRingR
  letI := z₁.commRingK
  letI := z₁.commRingL
  letI := z₁.algebraRK
  letI := z₁.algebraRL
  letI := z₁.algebraKL
  letI := z₁.scalarTower
  letI := z₁.etaleKL
  letI := z₁.baseOpen
  letI := z₁.V_sourceOpen
  letI := z₁.etaleS
  letI := z₂.commRingR
  letI := z₂.commRingK
  letI := z₂.commRingL
  letI := z₂.algebraRK
  letI := z₂.algebraRL
  letI := z₂.algebraKL
  letI := z₂.scalarTower
  letI := z₂.etaleKL
  letI := z₂.baseOpen
  letI := z₂.V_sourceOpen
  letI := z₂.etaleS
  apply TopCat.Presheaf.IsSheaf.section_ext Line[B].isSheaf
  intro x hxV
  have hx1 : x ∈ z₁.V.source.opensRange := hi hxV
  have hx2 : x ∈ z₂.V.source.opensRange := hj hxV
  have hxInter : x ∈ V ⊓ z₁.V.source.opensRange ⊓ z₂.V.source.opensRange :=
    ⟨⟨hxV, hx1⟩, hx2⟩
  obtain ⟨t, ht, hxt, htsub⟩ :=
    (Scheme.isBasis_affineOpens B.W).exists_subset_of_mem_open hxInter
      (V ⊓ z₁.V.source.opensRange ⊓ z₂.V.source.opensRange).isOpen
  obtain ⟨V', hV'aff, rfl⟩ := ht
  have hV'V : V' ≤ V := fun y hy => (htsub hy).1.1
  have hle1' : V' ≤ z₁.V.source.opensRange := fun y hy => (htsub hy).1.2
  have hle2' : V' ≤ z₂.V.source.opensRange := fun y hy => (htsub hy).2
  have hxV' : x ∈ V' := hxt
  obtain ⟨V'', hV''aff, hxV'', hV''le, ⟨w⟩⟩ :=
    commonRefinementDatum r hr z₁ z₂ hV'aff hle1' hle2' hxt
  have hle1'' := hV''le.trans hle1'
  have hle2'' := hV''le.trans hle2'
  have hV''V : V'' ≤ V := hV''le.trans hV'V
  letI := w.commRingRstar
  letI := w.commRingKstar
  letI := w.algebraRstarKstar
  letI := w.algebraRstarLstar
  letI := w.algebraKstarLstar
  letI := w.scalarTowerStar
  letI := w.etaleStar
  letI := w.algebraZ1R
  letI := w.algebraZ1K
  letI := w.algebraZ1L
  letI := w.algebraZ1RKstar
  letI := w.algebraZ1RLstar
  letI := w.scalarTowerZ1K
  letI := w.scalarTowerZ1L
  letI := w.algebraZ2R
  letI := w.algebraZ2K
  letI := w.algebraZ2L
  letI := w.algebraZ2RKstar
  letI := w.algebraZ2RLstar
  letI := w.scalarTowerZ2K
  letI := w.scalarTowerZ2L
  letI := w.baseStarOpen
  letI := w.etaleSstar
  letI := w.etaleT1
  letI := w.etaleT2
  letI := w.Vstar.sourceOpen
  have hleW : V'' ≤ w.Vstar.source.opensRange := by
    have e : w.Vstar.source.opensRange = V'' := by
      simp only [w.hvB, hV''aff.opensRange_fromSpec]
    rw [e]
  let wdatum : ChartComparisonAffineLocalData A B r hr x :=
    ⟨w.Rstar, w.Kstar, Γ(B.W, V''), w.baseStar, w.Ustar, w.Vstar, w.Dstar, w.Tstar,
      w.sstar, w.hsstar, w.hvstar, w.hrstar, w.liftUstar, w.liftVstar,
      by
        have e : w.Vstar.source.opensRange = V'' := by
          simp only [w.hvB, hV''aff.opensRange_fromSpec]
        rw [e]; exact hxV''⟩
  let mV'' := ((Scheme.Modules.pullback r).obj Line[A]).val.map (homOfLE hV''V).op m
  have hPhi1 := phiOfDatum_over_affine r hr z₁ hV''aff hle1'' V'' le_rfl mV''
  have hPhi2 := phiOfDatum_over_affine r hr z₂ hV''aff hle2'' V'' le_rfl mV''
  have hPhiW := phiOfDatum_over_affine r hr wdatum hV''aff hleW V'' le_rfl mV''
  have key1 := thetaPullback_eq_common r hr z₁ hV''aff hle1'' w.Ustar w.Vstar w.Dstar
    w.Tstar w.sstar w.hsstar w.hvstar w.hrstar w.liftUstar w.liftVstar w.hvB hleW
    w.T1star w.t₁ w.ht₁ w.hvT1 w.hvU1 w.hvV1 w.hvT1' w.liftU1star w.liftV1star
    w.liftT1star w.resU1 w.resT1 w.resV1 w.hσR1 w.hσK1
    w.hσL1 w.hσVsrc1 w.hσUamb1 w.hσTamb1 w.hσVamb1 w.hKL1 w.hliftU1 w.hliftV1
  have key2 := thetaPullback_eq_common r hr z₂ hV''aff hle2'' w.Ustar w.Vstar w.Dstar
    w.Tstar w.sstar w.hsstar w.hvstar w.hrstar w.liftUstar w.liftVstar w.hvB hleW
    w.T2star w.t₂ w.ht₂ w.hvT2 w.hvU2 w.hvV2 w.hvT2' w.liftU2star w.liftV2star
    w.liftT2star w.resU2 w.resT2 w.resV2 w.hσR2 w.hσK2
    w.hσL2 w.hσVsrc2 w.hσUamb2 w.hσTamb2 w.hσVamb2 w.hKL2 w.hliftU2 w.hliftV2
  have hTw := thetaOfDatum_eq_affCompTheta r hr wdatum
  rw [chartComparisonSourceIso_eq_ofSource] at hPhi1 hPhi2 hPhiW
  rw [hTw] at hPhiW
  have hn1 : ConcreteCategory.hom
        ((chartComparisonAffinePhiOfDatum r hr z₁).hom.val.app
          (op (Over.mk (homOfLE (hV''V.trans hi))))) mV'' =
      Line[B].val.map (homOfLE hV''V).op
        (ConcreteCategory.hom
          ((chartComparisonAffinePhiOfDatum r hr z₁).hom.val.app
            (op (Over.mk (homOfLE hi)))) m) := by
    let φ1 : ((Scheme.Modules.pullback r).obj Line[A]).over
          z₁.V.source.opensRange ⟶ Line[B].over z₁.V.source.opensRange :=
      (chartComparisonAffinePhiOfDatum r hr z₁).hom
    have hn1eq := ConcreteCategory.congr_hom
      (φ1.val.naturality
        (@CategoryTheory.Over.homMk B.W.Opens _ z₁.V.source.opensRange (Over.mk (homOfLE (hV''V.trans hi)))
          (Over.mk (homOfLE hi)) (homOfLE hV''V)
          (CategoryTheory.homOfLE_comp hV''V hi)).op)
      (m : ↥((((Scheme.Modules.pullback r).obj Line[A]).over
        z₁.V.source.opensRange).val.obj (op (Over.mk (homOfLE hi)))))
    exact hn1eq
  have hn2 : ConcreteCategory.hom
        ((chartComparisonAffinePhiOfDatum r hr z₂).hom.val.app
          (op (Over.mk (homOfLE (hV''V.trans hj))))) mV'' =
      Line[B].val.map (homOfLE hV''V).op
        (ConcreteCategory.hom
          ((chartComparisonAffinePhiOfDatum r hr z₂).hom.val.app
            (op (Over.mk (homOfLE hj)))) m) := by
    let φ2 : ((Scheme.Modules.pullback r).obj Line[A]).over
          z₂.V.source.opensRange ⟶ Line[B].over z₂.V.source.opensRange :=
      (chartComparisonAffinePhiOfDatum r hr z₂).hom
    have hn2eq := ConcreteCategory.congr_hom
      (φ2.val.naturality
        (@CategoryTheory.Over.homMk B.W.Opens _ z₂.V.source.opensRange (Over.mk (homOfLE (hV''V.trans hj)))
          (Over.mk (homOfLE hj)) (homOfLE hV''V)
          (CategoryTheory.homOfLE_comp hV''V hj)).op)
      (m : ↥((((Scheme.Modules.pullback r).obj Line[A]).over
        z₂.V.source.opensRange).val.obj (op (Over.mk (homOfLE hj)))))
    exact hn2eq
  refine ⟨V'', hV''V, hxV'', ?_⟩
  exact (hn1.symm).trans
    (((hPhi1.trans (congrArg (fun f : ((Scheme.Modules.pullback r).obj Line[A]).over V'' ⟶ Line[B].over V'' => ConcreteCategory.hom
        (f.val.app (op (Over.mk (homOfLE le_rfl)))) mV'') key1)).trans
      ((congrArg (fun f : ((Scheme.Modules.pullback r).obj Line[A]).over V'' ⟶ Line[B].over V'' => ConcreteCategory.hom
        (f.val.app (op (Over.mk (homOfLE le_rfl)))) mV'') key2.symm).trans hPhi2.symm)).trans
      hn2)

/-- A global isomorphism restricting to the transported affine comparison of one
chosen datum at every point is normalized: its restriction to every affine
presentation is the affine comparison of that presentation. -/
private theorem chartComparisonAffinePhiOfDatum_normalizes
    {S C : Scheme.{u}} {f : C ⟶ S} (A B : LCICurveChart f)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    (d : ∀ x : B.W, ChartComparisonAffineLocalData A B r hr x)
    (θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B])
    (hθ : by
      refine ∀ x : B.W, ?_
      letI := (d x).commRingR
      letI := (d x).commRingK
      letI := (d x).commRingL
      letI := (d x).algebraRK
      letI := (d x).algebraRL
      letI := (d x).algebraKL
      letI := (d x).scalarTower
      letI := (d x).etaleKL
      letI := (d x).baseOpen
      letI := (d x).V_sourceOpen
      letI := (d x).etaleS
      exact θ.hom.over (d x).V.source.opensRange =
        (chartComparisonAffinePhiOfDatum r hr (d x)).hom) :
    IsNormalizedLCIChartComparison r hr θ := by
  rw [IsNormalizedLCIChartComparison_eq]
  intro R K L _ _ _ _ _ _ _ _ base _ U V D T s _ hs hv hr_source liftU liftV
  intro hId comparisonUT comparisonVT
  letI : IsOpenImmersion V.source := V.sourceOpen
  by_cases hEmpty : IsEmpty (Spec (CommRingCat.of L))
  · apply Iso.ext
    refine Scheme.Modules.hom_ext _ _ fun W => ?_
    ext m
    apply TopCat.Presheaf.IsSheaf.section_ext
      ((Scheme.Modules.pullback V.source).obj Line[B]).isSheaf
    intro p _
    exact False.elim (hEmpty.false p)
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hEmpty
    let x₀ : B.W := V.source.base p₀
    let z : ChartComparisonAffineLocalData A B r hr x₀ :=
      { R := R
        K := K
        L := L
        base := base
        U := U
        V := V
        D := D
        T := T
        s := s
        hs := hs
        hv := hv
        hr_source := hr_source
        liftU := liftU
        liftV := liftV
        point_mem_source := ⟨p₀, rfl⟩ }
    let Uz : B.W.Opens := z.V.source.opensRange
    let M : B.W.Modules := (Scheme.Modules.pullback r).obj Line[A]
    let N : B.W.Modules := Line[B]
    have hPhi : θ.hom.over Uz = (chartComparisonAffinePhiOfDatum r hr z).hom := by
      apply SheafOfModules.hom_ext
      ext W m
      let W₀ : B.W.Opens := W.unop.left
      have hW₀ : W₀ ≤ Uz := leOfHom W.unop.hom
      apply TopCat.Presheaf.IsSheaf.section_ext Line[B].isSheaf
      intro y hyW
      letI := (d y).commRingR
      letI := (d y).commRingK
      letI := (d y).commRingL
      letI := (d y).algebraRK
      letI := (d y).algebraRL
      letI := (d y).algebraKL
      letI := (d y).scalarTower
      letI := (d y).etaleKL
      letI := (d y).baseOpen
      letI := (d y).V_sourceOpen
      letI := (d y).etaleS
      let V₀ : B.W.Opens := W₀ ⊓ (d y).V.source.opensRange
      have hV₀W : V₀ ≤ W₀ := inf_le_left
      have hyV₀ : y ∈ V₀ := ⟨hyW, (d y).point_mem_source⟩
      have hV₀z : V₀ ≤ Uz := hV₀W.trans hW₀
      have hV₀d : V₀ ≤ (d y).V.source.opensRange := inf_le_right
      refine ⟨V₀, hV₀W, hyV₀, ?_⟩
      let mV₀ : M.val.obj (op V₀) := M.val.map (homOfLE hV₀W).op m
      have hnθ : Line[B].val.map (homOfLE hV₀W).op
            (ConcreteCategory.hom ((θ.hom.over Uz).val.app W) m) =
          ConcreteCategory.hom (θ.hom.val.app (op V₀)) mV₀ := by
        exact (ConcreteCategory.congr_hom (θ.hom.val.naturality (homOfLE hV₀W).op) m).symm
      have hnd : ConcreteCategory.hom (θ.hom.val.app (op V₀)) mV₀ =
          ConcreteCategory.hom
            ((chartComparisonAffinePhiOfDatum r hr (d y)).hom.val.app
              (op (Over.mk (homOfLE hV₀d)))) mV₀ := by
        have h1 := congrArg
          (fun φ : M.over (d y).V.source.opensRange ⟶ N.over (d y).V.source.opensRange =>
            ConcreteCategory.hom (φ.val.app (op (Over.mk (homOfLE hV₀d)))) mV₀)
          (hθ y)
        exact h1
      have hov : ConcreteCategory.hom
            ((chartComparisonAffinePhiOfDatum r hr (d y)).hom.val.app
              (op (Over.mk (homOfLE hV₀d)))) mV₀ =
          ConcreteCategory.hom
            ((chartComparisonAffinePhiOfDatum r hr z).hom.val.app
              (op (Over.mk (homOfLE hV₀z)))) mV₀ :=
        chartComparisonAffinePhiOfDatum_overlap A B r hr (d y) z V₀ hV₀d hV₀z mV₀
      have hnz : ConcreteCategory.hom
            ((chartComparisonAffinePhiOfDatum r hr z).hom.val.app
              (op (Over.mk (homOfLE hV₀z)))) mV₀ =
          Line[B].val.map (homOfLE hV₀W).op
            (ConcreteCategory.hom
              ((chartComparisonAffinePhiOfDatum r hr z).hom.val.app W) m) := by
        let φz : M.over Uz ⟶ N.over Uz := (chartComparisonAffinePhiOfDatum r hr z).hom
        have hnat := ConcreteCategory.congr_hom
          (φz.val.naturality
            (@CategoryTheory.Over.homMk B.W.Opens _ Uz
              (Over.mk (homOfLE hV₀z)) W.unop (homOfLE hV₀W)
              (Subsingleton.elim _ _)).op)
          (m : ↥((M.over Uz).val.obj W))
        exact hnat
      exact hnθ.trans (hnd.trans (hov.trans hnz))
    let e := z.V.source.isoOpensRange
    let hι : e.inv ≫ z.V.source = Uz.ι := Scheme.Hom.isoOpensRange_inv_comp z.V.source
    let Θ := chartComparisonAffineThetaOfDatum r hr z
    let Θι : (Scheme.Modules.pullback Uz.ι).obj M ≅ (Scheme.Modules.pullback Uz.ι).obj N :=
      ((Scheme.Modules.pullbackCongr hι).app M).symm ≪≫
      ((Scheme.Modules.pullbackComp e.inv z.V.source).app M).symm ≪≫
      (Scheme.Modules.pullback e.inv).mapIso Θ ≪≫
      (Scheme.Modules.pullbackComp e.inv z.V.source).app N ≪≫
      (Scheme.Modules.pullbackCongr hι).app N
    have hRestrict : (Scheme.Modules.restrictFunctor Uz.ι).map θ.hom =
        ((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app M).hom ≫
          Θι.hom ≫ ((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app N).inv := by
      have hfun := congrArg (Scheme.Modules.overEquiv Uz).functor.map hPhi
      have hLHS : (Scheme.Modules.overEquiv Uz).functor.map (θ.hom.over Uz) =
          ((Scheme.Modules.overFunctorEquiv Uz).app M).hom ≫
            (Scheme.Modules.restrictFunctor Uz.ι).map θ.hom ≫
            ((Scheme.Modules.overFunctorEquiv Uz).app N).inv := by
        rw [← cancel_mono (((Scheme.Modules.overFunctorEquiv Uz).app N).hom)]
        simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
        exact (Scheme.Modules.overFunctorEquiv Uz).hom.naturality θ.hom
      have hRHS : (Scheme.Modules.overEquiv Uz).functor.map
            (chartComparisonAffinePhiOfDatum r hr z).hom =
          ((Scheme.Modules.overFunctorEquiv Uz).app M).hom ≫
            ((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app M).hom ≫
            Θι.hom ≫ ((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app N).inv ≫
            ((Scheme.Modules.overFunctorEquiv Uz).app N).inv := by
        let Θrestrict : (Scheme.Modules.restrictFunctor Uz.ι).obj M ≅
            (Scheme.Modules.restrictFunctor Uz.ι).obj N :=
          (Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app M ≪≫ Θι ≪≫
            ((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app N).symm
        have hφIso : (Scheme.Modules.overEquiv Uz).functor.mapIso
              (chartComparisonAffinePhiOfDatum r hr z) =
            ((Scheme.Modules.overEquiv Uz).functor.mapIso (Scheme.Modules.overIso M Uz)).symm ≪≫
              (Scheme.Modules.overEquiv Uz).functor.mapIso
                ((Scheme.Modules.overEquiv Uz).inverse.mapIso Θrestrict) ≪≫
              (Scheme.Modules.overEquiv Uz).functor.mapIso (Scheme.Modules.overIso N Uz) := by
          dsimp only [chartComparisonAffinePhiOfDatum]
          simp [Scheme.Modules.overIso, Θrestrict, Θι, Θ, e, Uz, M, N]
        have h := congrArg Iso.hom hφIso
        rw [overEquiv_mapIso_chartComparisonOverIso Uz M,
          overEquiv_mapIso_chartComparisonOverIso Uz N] at h
        simpa only [Functor.mapIso_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Iso.app_hom, Iso.app_inv, Equivalence.fun_inv_map, Equivalence.counit,
          Equivalence.counitInv, Iso.inv_hom_id_app_assoc, Category.assoc, Θrestrict] using h
      rw [hLHS, hRHS] at hfun
      apply (cancel_epi (((Scheme.Modules.overFunctorEquiv Uz).app M).hom)).mp
      apply (cancel_mono (((Scheme.Modules.overFunctorEquiv Uz).app N).inv)).mp
      simpa only [Category.assoc] using hfun
    have hPullU : (Scheme.Modules.pullback Uz.ι).map θ.hom = Θι.hom := by
      apply (cancel_epi (((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app M).hom)).mp
      apply (cancel_mono (((Scheme.Modules.restrictFunctorIsoPullback Uz.ι).app N).inv)).mp
      have hnat := (Scheme.Modules.restrictFunctorIsoPullback Uz.ι).hom.naturality θ.hom
      simp only [Iso.app_hom, Iso.app_inv, Category.assoc] at hRestrict ⊢
      rw [← reassoc_of% hnat, Iso.hom_inv_id_app, Category.comp_id]
      exact hRestrict
    have hPullE : (Scheme.Modules.pullback e.inv).map
          ((Scheme.Modules.pullback z.V.source).map θ.hom) =
        (Scheme.Modules.pullback e.inv).map Θ.hom := by
      have h1 : ((Scheme.Modules.pullbackCongr hι).app M).inv ≫
            ((Scheme.Modules.pullbackComp e.inv z.V.source).app M).inv ≫
            (Scheme.Modules.pullback e.inv).map ((Scheme.Modules.pullback z.V.source).map θ.hom) ≫
            ((Scheme.Modules.pullbackComp e.inv z.V.source).app N).hom ≫
            ((Scheme.Modules.pullbackCongr hι).app N).hom =
          (Scheme.Modules.pullback Uz.ι).map θ.hom := by
        apply (cancel_epi (((Scheme.Modules.pullbackCongr hι).app M).hom)).mp
        apply (cancel_mono (((Scheme.Modules.pullbackCongr hι).app N).inv)).mp
        simp only [Iso.app_hom, Iso.app_inv, Category.assoc, Iso.hom_inv_id_app_assoc,
          Iso.hom_inv_id_app, Category.comp_id]
        rw [← reassoc_of% ((Scheme.Modules.pullbackCongr hι).hom.naturality θ.hom),
          Iso.hom_inv_id_app, Category.comp_id]
        apply (cancel_epi (((Scheme.Modules.pullbackComp e.inv z.V.source).app M).hom)).mp
        simp only [Iso.app_hom, Iso.app_inv, Category.assoc, Iso.hom_inv_id_app_assoc]
        exact (Scheme.Modules.pullbackComp e.inv z.V.source).hom.naturality θ.hom
      rw [hPullU] at h1
      dsimp only [Θι] at h1
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at h1
      apply (cancel_epi (((Scheme.Modules.pullbackComp e.inv z.V.source).app M).inv)).mp
      apply (cancel_epi (((Scheme.Modules.pullbackCongr hι).app M).inv)).mp
      apply (cancel_mono (((Scheme.Modules.pullbackComp e.inv z.V.source).app N).hom)).mp
      apply (cancel_mono (((Scheme.Modules.pullbackCongr hι).app N).hom)).mp
      simpa only [Category.assoc] using h1
    have hTheta : (Scheme.Modules.pullback z.V.source).map θ.hom = Θ.hom := by
      let η : Scheme.Modules.pullback e.inv ⋙ Scheme.Modules.pullback e.hom ≅
          𝟭 (Spec (CommRingCat.of L)).Modules :=
        Scheme.Modules.pullbackComp e.hom e.inv ≪≫
          Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫
          Scheme.Modules.pullbackId (Spec (CommRingCat.of L))
      have h1 := η.hom.naturality ((Scheme.Modules.pullback z.V.source).map θ.hom)
      have h2 := η.hom.naturality Θ.hom
      have h3 : (Scheme.Modules.pullback e.hom).map
            ((Scheme.Modules.pullback e.inv).map ((Scheme.Modules.pullback z.V.source).map θ.hom)) =
          (Scheme.Modules.pullback e.hom).map ((Scheme.Modules.pullback e.inv).map Θ.hom) :=
        congrArg (Scheme.Modules.pullback e.hom).map hPullE
      rw [← cancel_epi (η.hom.app _)]
      exact h1.symm.trans ((congrArg (· ≫ η.hom.app _) h3).trans h2)
    have hThetaIso : (Scheme.Modules.pullback z.V.source).mapIso θ = Θ :=
      Iso.ext hTheta
    have hUT_eq : comparisonUT =
        affCompTheta U T (s ≫ r) (by rw [← Category.assoc, hv, hr_source]) liftU := by
      apply affCompTheta_eq_of_spec
      letI := A.smooth
      letI := D.smooth
      letI := U.smooth
      letI := T.smooth
      letI := U.ambientOpen
      letI := T.ambientOpen
      letI := U.sourceOpen
      letI := T.sourceOpen
      have hUT : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
          T.source ≫ (s ≫ r) := by rw [← Category.assoc, hv, hr_source]
      let normalized := affine_orientation_comparison base (s ≫ r) A.p D.p
        A.d D.d A.positive D.positive A.i D.i A.regular D.regular A.conormalRank D.conormalRank
        U.source T.source hUT U.extension T.extension U.ambient T.ambient U.overBase T.overBase
        U.cartesian T.cartesian liftU
      intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁
        hCP hCQ _ _ _ _ _ _ _ _
        isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
      intro φ f _ Tr t₀ t₁ hT m_b m_c hm_b hm_c b c _ _ hb₀ hb₁ hc₀ hc₁ hisComp hHom
      have huniq := (normalized.2 hCP hCQ).2
      exact Classical.choose_spec (ExistsUnique.exists huniq) φ f Tr t₀ t₁ hT
        m_b m_c hm_b hm_c b c hb₀ hb₁ hc₀ hc₁ hisComp hHom
    have hVT_eq : comparisonVT =
        affCompTheta V T s (hId.trans hv.symm) liftV := by
      apply affCompTheta_eq_of_spec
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
      intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP₀ EP₁ EQ₀ EQ₁
        hCP hCQ _ _ _ _ _ _ _ _
        isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
      intro φ f _ Tr t₀ t₁ hT m_b m_c hm_b hm_c b c _ _ hb₀ hb₁ hc₀ hc₁ hisComp hHom
      have huniq := (normalized.2 hCP hCQ).2
      exact Classical.choose_spec (ExistsUnique.exists huniq) φ f Tr t₀ t₁ hT
        m_b m_c hm_b hm_c b c hb₀ hb₁ hc₀ hc₁ hisComp hHom
    have hEq := thetaOfDatum_eq_affCompTheta r hr z
    rw [hUT_eq, hVT_eq]
    change ((Scheme.Modules.pullbackCongr z.hr_source).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp z.V.source r).app Line[A]).symm) ≪≫
      (Scheme.Modules.pullback z.V.source).mapIso θ = _
    rw [hThetaIso]
    dsimp only [Θ]
    rw [hEq]
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]

/-- The normalized affine comparisons form a compatible local family on an open cover:
for a family of compatible affine comparison data whose source ranges cover the target
chart, the local isomorphisms are the transports of the ratios of the affine
comparisons (`chartComparisonAffinePhiOfDatum` of each datum), they agree on overlaps,
and every global isomorphism extending them is normalized. -/
@[blueprint "chart_comparison_gluing.local_data"]
theorem chartComparisonLocalDataExists
    {S C : Scheme.{u}} (f : C ⟶ S)
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    ∃ (ι : Type u) (U : ι → B.W.Opens),
      (iSup U = ⊤) ∧
      ∃ φ : ∀ i,
          ((Scheme.Modules.pullback r).obj Line[A]).over (U i) ≅ (Line[B]).over (U i),
        (∀ i, ∃ (y : B.W) (z : ChartComparisonAffineLocalData A B r hr y),
          (U i = by
            letI := z.commRingR
            letI := z.commRingK
            letI := z.commRingL
            letI := z.algebraRK
            letI := z.algebraRL
            letI := z.algebraKL
            letI := z.scalarTower
            letI := z.etaleKL
            letI := z.baseOpen
            letI := z.V_sourceOpen
            letI := z.etaleS
            exact z.V.source.opensRange) ∧
          HEq (φ i) (chartComparisonAffinePhiOfDatum r hr z)) ∧
        (∀ i j (V : B.W.Opens) (hi : V ≤ U i) (hj : V ≤ U j)
          (m : ((Scheme.Modules.pullback r).obj Line[A]).val.obj (op V)),
          (ConcreteCategory.hom
            ((φ i).hom.val.app (op (Over.mk (homOfLE hi))))) m =
          (ConcreteCategory.hom
            ((φ j).hom.val.app (op (Over.mk (homOfLE hj))))) m) ∧
        (∀ θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B],
          (∀ i, θ.hom.over (U i) = (φ i).hom) →
          IsNormalizedLCIChartComparison r hr θ) := by
  classical
  let d : ∀ x : B.W, ChartComparisonAffineLocalData A B r hr x := fun x =>
    Classical.choice (chartComparisonAffineLocalData_cover f A B r hr x)
  let U : B.W → B.W.Opens := fun x => by
    letI := (d x).commRingR
    letI := (d x).commRingK
    letI := (d x).commRingL
    letI := (d x).algebraRK
    letI := (d x).algebraRL
    letI := (d x).algebraKL
    letI := (d x).scalarTower
    letI := (d x).etaleKL
    letI := (d x).baseOpen
    letI := (d x).V_sourceOpen
    letI := (d x).etaleS
    exact (d x).V.source.opensRange
  refine ⟨B.W, U, ?_, fun i => chartComparisonAffinePhiOfDatum r hr (d i), ?_, ?_, ?_⟩
  · ext x
    rw [TopologicalSpace.Opens.coe_iSup]
    simp only [Set.mem_iUnion]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨x, (d x).point_mem_source⟩
  · intro i
    exact ⟨i, d i, rfl, HEq.refl _⟩
  · intro i j V hi hj m
    exact chartComparisonAffinePhiOfDatum_overlap A B r hr (d i) (d j) V hi hj m
  · intro θ hθ
    exact chartComparisonAffinePhiOfDatum_normalizes A B r hr d θ hθ

end HodgeAtoms
