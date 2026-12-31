module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.local_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.affine_orientation_square

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

private theorem pullbackComp_inv_app_comp_pullbackCongr_local
    {X Y Z : Scheme.{u}} {a b : X ⟶ Y} (p : a = b) (f : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp a f).inv.app M ≫
        (Scheme.Modules.pullbackCongr p).hom.app ((Scheme.Modules.pullback f).obj M) =
      eqToHom (by rw [p]) ≫ (Scheme.Modules.pullbackComp b f).inv.app M := by
  subst p
  simp [Scheme.Modules.pullbackCongr]

private theorem pullbackCongr_hom_app_eqToHom_local
    {X Y : Scheme.{u}} {f g : X ⟶ Y} (p : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr p).hom.app M =
      eqToHom (congrArg (fun f => (Scheme.Modules.pullback f).obj M) p) := by
  subst p
  simp [Scheme.Modules.pullbackCongr]

private theorem pullbackCoherence_local_agreement
    {SL SM SK AW BW DW : Scheme.{u}}
    (kL : SL ⟶ SK) (ua : SK ⟶ AW) (mL : SL ⟶ SM) (kM : SM ⟶ SK)
    (ub : SM ⟶ BW) (v : SL ⟶ DW) (s : DW ⟶ BW) (r : BW ⟶ AW)
    (hKL : kL ≫ ua = v ≫ s ≫ r)
    (hAT : kL ≫ ua = mL ≫ (kM ≫ ua))
    (hAB : kM ≫ ua = ub ≫ r)
    (hBD : mL ≫ ub = v ≫ s)
    (M : AW.Modules) :
    ((Scheme.Modules.pullbackCongr hKL).app M).hom ≫
        ((Scheme.Modules.pullbackComp v (s ≫ r)).app M).inv ≫
        (Scheme.Modules.pullback v).map ((Scheme.Modules.pullbackComp s r).app M).inv =
      (((Scheme.Modules.pullbackCongr hAT).app M) ≪≫
          ((Scheme.Modules.pullbackComp mL (kM ≫ ua)).app M).symm).hom ≫
        (Scheme.Modules.pullback mL).map
          (((Scheme.Modules.pullbackCongr hAB).app M).hom ≫
            ((Scheme.Modules.pullbackComp ub r).app M).inv) ≫
        (((Scheme.Modules.pullbackComp mL ub).app
            ((Scheme.Modules.pullback r).obj M)) ≪≫
          (Scheme.Modules.pullbackCongr hBD).app
            ((Scheme.Modules.pullback r).obj M) ≪≫
          ((Scheme.Modules.pullbackComp v s).app
            ((Scheme.Modules.pullback r).obj M)).symm).hom := by
  have stepC : ∀ {Z : SL.Modules}
      (h : (Scheme.Modules.pullback (v ≫ s)).obj
        ((Scheme.Modules.pullback r).obj M) ⟶ Z),
      (Scheme.Modules.pullbackComp (mL ≫ ub) r).inv.app M ≫
          (Scheme.Modules.pullbackCongr hBD).hom.app
            ((Scheme.Modules.pullback r).obj M) ≫ h =
        eqToHom (by rw [hBD]) ≫
          (Scheme.Modules.pullbackComp (v ≫ s) r).inv.app M ≫ h := by
    intro Z h
    rw [← Category.assoc, pullbackComp_inv_app_comp_pullbackCongr_local hBD r M]
    exact Category.assoc _ _ _
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.map_comp,
    Category.assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    stepC, Iso.inv_hom_id_app_assoc]
  simp only [pullbackCongr_hom_app_eqToHom_local, eqToHom_trans_assoc]

/-- On the affine presentation of `D` in adapted three-chart data, the composite of normalized
comparisons along `r` and `s` agrees with a normalized comparison along `s ≫ r`. -/
@[blueprint "normalized_chart_comparison_comp.local_agreement"]
theorem normalizedCompositeLocalData_agree
    {S C : Scheme.{u}} {f : C ⟶ S} {A B D : LCICurveChart f}
    (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) [Etale r] [Etale s]
    (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e)
    (θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B])
    (φ : (Scheme.Modules.pullback s).obj Line[B] ≅ Line[D])
    (hθ : IsNormalizedLCIChartComparison r hr θ)
    (hφ : IsNormalizedLCIChartComparison s hs φ)
    (ψ : (Scheme.Modules.pullback (s ≫ r)).obj Line[A] ≅ Line[D])
    (hψ : IsNormalizedLCIChartComparison (s ≫ r) (by rw [Category.assoc, hr, hs]) ψ)
    {x : D.W} (z : NormalizedCompositeLocalData A B D r s x) :
    (Scheme.Modules.pullback z.V.source).map
        (((Scheme.Modules.pullbackComp s r).app Line[A]).inv ≫
          (Scheme.Modules.pullback s).map θ.hom ≫ φ.hom) =
      (Scheme.Modules.pullback z.V.source).map ψ.hom := by
  have : Algebra.Etale z.K z.L := Algebra.Etale.comp z.K z.M z.L
  have hKL : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source =
      z.V.source ≫ s ≫ r := by
    rw [IsScalarTower.algebraMap_eq z.K z.M z.L, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc, z.hAB, ← Category.assoc, z.hBD, Category.assoc]
  -- The three normalization tests supplied by the data.
  rw [IsNormalizedLCIChartComparison_eq] at hθ hφ hψ
  have testθ := hθ z.UA z.UB z.DB z.TB z.sB z.hsB z.hvB z.hAB z.liftAB z.liftBB
  have testφ := hφ z.UB z.V z.E z.T z.t z.ht z.hvT z.hBD z.liftBT z.liftDT
  have testψ := hψ z.UA z.V z.E z.T z.t z.ht z.hvT hKL z.liftAT z.liftDT
  -- Named copies of the affine comparisons in `testθ`, for the defeq check.
  let cAB : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source)).obj Line[A] ≅
      (Scheme.Modules.pullback z.TB.source).obj Line[z.DB] := by
    letI := A.smooth
    letI := z.DB.smooth
    letI := z.UA.smooth
    letI := z.TB.smooth
    letI := z.UA.ambientOpen
    letI := z.TB.ambientOpen
    letI := z.UA.sourceOpen
    letI := z.TB.sourceOpen
    have hUT : Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source =
        z.TB.source ≫ (z.sB ≫ r) := by rw [← Category.assoc, z.hvB, z.hAB]
    let normalized := affine_orientation_comparison z.base (z.sB ≫ r) A.p z.DB.p
      A.d z.DB.d A.positive z.DB.positive A.i z.DB.i A.regular z.DB.regular
      A.conormalRank z.DB.conormalRank z.UA.source z.TB.source hUT z.UA.extension
      z.TB.extension z.UA.ambient z.TB.ambient z.UA.overBase z.TB.overBase
      z.UA.cartesian z.TB.cartesian z.liftAB
    obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
      detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
    exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget
      conormalTarget detDiffSource detDiffTarget detConormalSource
      detConormalTarget).2.exists.choose
  have hIdM : Spec.map (CommRingCat.ofHom (algebraMap z.M z.M)) ≫ z.UB.source =
      z.UB.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of z.M)) ≫ z.UB.source = z.UB.source
    simp
  let cBB : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.M)) ≫ z.UB.source)).obj Line[B] ≅
      (Scheme.Modules.pullback z.TB.source).obj Line[z.DB] := by
    letI := B.smooth
    letI := z.DB.smooth
    letI := z.UB.smooth
    letI := z.TB.smooth
    letI := z.UB.ambientOpen
    letI := z.TB.ambientOpen
    letI := z.UB.sourceOpen
    letI := z.TB.sourceOpen
    let normalized := affine_orientation_comparison z.base z.sB B.p z.DB.p
      B.d z.DB.d B.positive z.DB.positive B.i z.DB.i B.regular z.DB.regular
      B.conormalRank z.DB.conormalRank z.UB.source z.TB.source (hIdM.trans z.hvB.symm)
      z.UB.extension z.TB.extension z.UB.ambient z.TB.ambient z.UB.overBase z.TB.overBase
      z.UB.cartesian z.TB.cartesian z.liftBB
    obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
      detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
    exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget
      conormalTarget detDiffSource detDiffTarget detConormalSource
      detConormalTarget).2.exists.choose
  have testθ2 : (Scheme.Modules.pullbackCongr z.hAB).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp z.UB.source r).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback z.UB.source).mapIso θ =
      cAB ≪≫ cBB.symm ≪≫ (Scheme.Modules.pullbackCongr hIdM).app Line[B] := testθ
  have hIdL : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source =
      z.V.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of z.L)) ≫ z.V.source = z.V.source
    simp
  let cBT : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source)).obj Line[B] ≅
      (Scheme.Modules.pullback z.T.source).obj Line[z.E] := by
    letI := B.smooth
    letI := z.E.smooth
    letI := z.UB.smooth
    letI := z.T.smooth
    letI := z.UB.ambientOpen
    letI := z.T.ambientOpen
    letI := z.UB.sourceOpen
    letI := z.T.sourceOpen
    have hUT : Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source =
        z.T.source ≫ (z.t ≫ s) := by
      rw [← Category.assoc, z.hvT]
      exact z.hBD
    let normalized := affine_orientation_comparison z.base (z.t ≫ s) B.p z.E.p
      B.d z.E.d B.positive z.E.positive B.i z.E.i B.regular z.E.regular
      B.conormalRank z.E.conormalRank z.UB.source z.T.source hUT z.UB.extension
      z.T.extension z.UB.ambient z.T.ambient z.UB.overBase z.T.overBase
      z.UB.cartesian z.T.cartesian z.liftBT
    obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
      detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
    exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget
      conormalTarget detDiffSource detDiffTarget detConormalSource
      detConormalTarget).2.exists.choose
  let cDT : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source)).obj Line[D] ≅
      (Scheme.Modules.pullback z.T.source).obj Line[z.E] := by
    letI := D.smooth
    letI := z.E.smooth
    letI := z.V.smooth
    letI := z.T.smooth
    letI := z.V.ambientOpen
    letI := z.T.ambientOpen
    letI := z.V.sourceOpen
    letI := z.T.sourceOpen
    have hUT : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source =
        z.T.source ≫ z.t := hIdL.trans z.hvT.symm
    let normalized := affine_orientation_comparison z.base z.t D.p z.E.p
      D.d z.E.d D.positive z.E.positive D.i z.E.i D.regular z.E.regular
      D.conormalRank z.E.conormalRank z.V.source z.T.source hUT z.V.extension
      z.T.extension z.V.ambient z.T.ambient z.V.overBase z.T.overBase
      z.V.cartesian z.T.cartesian z.liftDT
    obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
      detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
    exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget
      conormalTarget detDiffSource detDiffTarget detConormalSource
      detConormalTarget).2.exists.choose
  let cAT : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source)).obj Line[A] ≅
      (Scheme.Modules.pullback z.T.source).obj Line[z.E] := by
    letI := A.smooth
    letI := z.E.smooth
    letI := z.UA.smooth
    letI := z.T.smooth
    letI := z.UA.ambientOpen
    letI := z.T.ambientOpen
    letI := z.UA.sourceOpen
    letI := z.T.sourceOpen
    have hUT : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source =
        z.T.source ≫ (z.t ≫ (s ≫ r)) := by
      rw [← Category.assoc, ← Category.assoc, z.hvT]
      exact hKL
    let normalized := affine_orientation_comparison z.base (z.t ≫ (s ≫ r)) A.p z.E.p
      A.d z.E.d A.positive z.E.positive A.i z.E.i A.regular z.E.regular
      A.conormalRank z.E.conormalRank z.UA.source z.T.source hUT z.UA.extension
      z.T.extension z.UA.ambient z.T.ambient z.UA.overBase z.T.overBase
      z.UA.cartesian z.T.cartesian z.liftAT
    obtain ⟨rankSource, rankTarget, diffSource, conormalSource, diffTarget, conormalTarget,
      detDiffSource, detDiffTarget, detConormalSource, detConormalTarget⟩ := normalized.1
    exact (@normalized.2 rankSource rankTarget diffSource conormalSource diffTarget
      conormalTarget detDiffSource detDiffTarget detConormalSource
      detConormalTarget).2.exists.choose
  have testφ2 : (Scheme.Modules.pullbackCongr z.hBD).app Line[B] ≪≫
        ((Scheme.Modules.pullbackComp z.V.source s).app Line[B]).symm ≪≫
        (Scheme.Modules.pullback z.V.source).mapIso φ =
      cBT ≪≫ cDT.symm ≪≫ (Scheme.Modules.pullbackCongr hIdL).app Line[D] := testφ
  have testψ2 : (Scheme.Modules.pullbackCongr hKL).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp z.V.source (s ≫ r)).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback z.V.source).mapIso ψ =
      cAT ≪≫ cDT.symm ≪≫ (Scheme.Modules.pullbackCongr hIdL).app Line[D] := testψ
  have cAB_eq : cAB = affCompTheta z.UA z.TB (z.sB ≫ r)
      (by rw [← Category.assoc, z.hvB, z.hAB]) z.liftAB :=
    inline_choose_eq_affCompTheta z.UA z.TB (z.sB ≫ r) _ z.liftAB
  have cBB_eq : cBB = affCompTheta z.UB z.TB z.sB (hIdM.trans z.hvB.symm) z.liftBB :=
    inline_choose_eq_affCompTheta z.UB z.TB z.sB _ z.liftBB
  have cBT_eq : cBT = affCompTheta z.UB z.T (z.t ≫ s)
      (by rw [← Category.assoc, z.hvT]; exact z.hBD) z.liftBT :=
    inline_choose_eq_affCompTheta z.UB z.T (z.t ≫ s) _ z.liftBT
  have cDT_eq : cDT = affCompTheta z.V z.T z.t (hIdL.trans z.hvT.symm) z.liftDT :=
    inline_choose_eq_affCompTheta z.V z.T z.t _ z.liftDT
  have cAT_eq : cAT = affCompTheta z.UA z.T (z.t ≫ (s ≫ r))
      (by rw [← Category.assoc, ← Category.assoc, z.hvT]; exact hKL) z.liftAT :=
    inline_choose_eq_affCompTheta z.UA z.T (z.t ≫ (s ≫ r)) _ z.liftAT
  -- Conversion isos between the pullbacks over `Spec M`, `Spec L` and the chart sources.
  have hAT' : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source =
      Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source) := by
    rw [IsScalarTower.algebraMap_eq z.K z.M z.L, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc]
  let convAT : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.UA.source)).obj Line[A] ≅
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).obj
        ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫
            z.UA.source)).obj Line[A]) :=
    (Scheme.Modules.pullbackCongr hAT').app Line[A] ≪≫
      ((Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
        (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source)).app
        Line[A]).symm
  have hconvAT : convAT =
      (Scheme.Modules.pullbackCongr hAT').app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))
          (Spec.map (CommRingCat.ofHom (algebraMap z.K z.M)) ≫ z.UA.source)).app
          Line[A]).symm := rfl
  let convB : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).obj
        ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.M)) ≫
            z.UB.source)).obj Line[B]) ≅
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source)).obj Line[B] :=
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).mapIso
        ((Scheme.Modules.pullbackCongr hIdM).app Line[B]) ≪≫
      (Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).app Line[B]
  have hconvB : convB =
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).mapIso
          ((Scheme.Modules.pullbackCongr hIdM).app Line[B]) ≪≫
        (Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).app Line[B] := rfl
  let σB : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).obj
        ((Scheme.Modules.pullback z.UB.source).obj Line[B]) ≅
      (Scheme.Modules.pullback z.V.source).obj
        ((Scheme.Modules.pullback s).obj Line[B]) :=
    (Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).app Line[B] ≪≫
      (Scheme.Modules.pullbackCongr z.hBD).app Line[B] ≪≫
      ((Scheme.Modules.pullbackComp z.V.source s).app Line[B]).symm
  have hσB : σB =
      (Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).app Line[B] ≪≫
        (Scheme.Modules.pullbackCongr z.hBD).app Line[B] ≪≫
        ((Scheme.Modules.pullbackComp z.V.source s).app Line[B]).symm := rfl
  let σA : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).obj
        ((Scheme.Modules.pullback z.UB.source).obj
          ((Scheme.Modules.pullback r).obj Line[A])) ≅
      (Scheme.Modules.pullback z.V.source).obj
        ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback r).obj Line[A])) :=
    (Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).app
        ((Scheme.Modules.pullback r).obj Line[A]) ≪≫
      (Scheme.Modules.pullbackCongr z.hBD).app ((Scheme.Modules.pullback r).obj Line[A]) ≪≫
      ((Scheme.Modules.pullbackComp z.V.source s).app
        ((Scheme.Modules.pullback r).obj Line[A])).symm
  have hσA : σA =
      (Scheme.Modules.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).app
          ((Scheme.Modules.pullback r).obj Line[A]) ≪≫
        (Scheme.Modules.pullbackCongr z.hBD).app ((Scheme.Modules.pullback r).obj Line[A]) ≪≫
        ((Scheme.Modules.pullbackComp z.V.source s).app
          ((Scheme.Modules.pullback r).obj Line[A])).symm := rfl
  -- Compare through a common extension of the two test presentations.
  have keyIso : convAT ≪≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).mapIso cAB ≪≫
        ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).mapIso cBB).symm ≪≫
        convB ≪≫ cBT = cAT := by
    rw [cAB_eq, cBB_eq, cBT_eq, cAT_eq]
    exact affineOrientationSquare hr hs z hKL hAT' hIdM
  have hθ := congrArg Iso.hom testθ2
  have hφ := congrArg Iso.hom testφ2
  have hψ := congrArg Iso.hom testψ2
  have hkey := congrArg Iso.hom keyIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv] at hθ hφ hψ hkey
  have hC2 : (((Scheme.Modules.pullbackCongr hKL).app Line[A]).hom ≫
        ((Scheme.Modules.pullbackComp z.V.source (s ≫ r)).app Line[A]).inv) ≫
        (Scheme.Modules.pullback z.V.source).map
          ((Scheme.Modules.pullbackComp s r).app Line[A]).inv =
      convAT.hom ≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
          (((Scheme.Modules.pullbackCongr z.hAB).app Line[A]).hom ≫
            ((Scheme.Modules.pullbackComp z.UB.source r).app Line[A]).inv) ≫
        σA.hom := by
    rw [Category.assoc]
    exact pullbackCoherence_local_agreement _ _ _ _ _ _ _ _ hKL hAT' z.hAB z.hBD _
  have natσ : σA.hom ≫
        (Scheme.Modules.pullback z.V.source).map ((Scheme.Modules.pullback s).map θ.hom) =
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
        ((Scheme.Modules.pullback z.UB.source).map θ.hom) ≫ σB.hom := by
    have n1 := (Scheme.Modules.pullbackComp z.V.source s).inv.naturality θ.hom
    have n2 := (Scheme.Modules.pullbackCongr z.hBD).hom.naturality θ.hom
    have n3 := (Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).hom.naturality θ.hom
    simp only [Functor.comp_map] at n1 n2 n3
    have n2a : ∀ {Z : (Spec (CommRingCat.of z.L)).Modules}
        (h : (Scheme.Modules.pullback (z.V.source ≫ s)).obj Line[B] ⟶ Z),
        (Scheme.Modules.pullbackCongr z.hBD).hom.app
            ((Scheme.Modules.pullback r).obj Line[A]) ≫
            (Scheme.Modules.pullback (z.V.source ≫ s)).map θ.hom ≫ h =
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source)).map θ.hom ≫
            (Scheme.Modules.pullbackCongr z.hBD).hom.app Line[B] ≫ h := by
      intro Z h
      rw [← Category.assoc, ← n2, Category.assoc]
    have n3a : ∀ {Z : (Spec (CommRingCat.of z.L)).Modules}
        (h : (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source)).obj Line[B] ⟶ Z),
        (Scheme.Modules.pullbackComp
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).hom.app
            ((Scheme.Modules.pullback r).obj Line[A]) ≫
            (Scheme.Modules.pullback
              (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)) ≫ z.UB.source)).map θ.hom ≫ h =
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
            ((Scheme.Modules.pullback z.UB.source).map θ.hom) ≫
            (Scheme.Modules.pullbackComp
              (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L))) z.UB.source).hom.app Line[B] ≫ h := by
      intro Z h
      rw [← Category.assoc, ← n3, Category.assoc]
    simp only [hσA, hσB, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc, ← n1, n2a, n3a]
  have hC2_assoc : ∀ {Z : (Spec (CommRingCat.of z.L)).Modules}
      (h : (Scheme.Modules.pullback z.V.source).obj
        ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback r).obj Line[A])) ⟶ Z),
      (((Scheme.Modules.pullbackCongr hKL).app Line[A]).hom ≫
          ((Scheme.Modules.pullbackComp z.V.source (s ≫ r)).app Line[A]).inv) ≫
          (Scheme.Modules.pullback z.V.source).map
            ((Scheme.Modules.pullbackComp s r).app Line[A]).inv ≫ h =
        convAT.hom ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
            (((Scheme.Modules.pullbackCongr z.hAB).app Line[A]).hom ≫
              ((Scheme.Modules.pullbackComp z.UB.source r).app Line[A]).inv) ≫
          σA.hom ≫ h := by
    intro Z h
    simp only [← Category.assoc, hC2]
  have hmap : ∀ {X Y Z : (Spec (CommRingCat.of z.M)).Modules}
      {W : (Spec (CommRingCat.of z.L)).Modules} (f : X ⟶ Y) (g : Y ⟶ Z)
      (h : (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).obj Z ⟶ W),
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map f ≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map g ≫ h =
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map (f ≫ g) ≫ h := by
    intro X Y Z W f g h
    rw [← Category.assoc, ← Functor.map_comp]
  have natσ_assoc : ∀ {Z : (Spec (CommRingCat.of z.L)).Modules}
      (h : (Scheme.Modules.pullback z.V.source).obj
        ((Scheme.Modules.pullback s).obj Line[B]) ⟶ Z),
      σA.hom ≫
          (Scheme.Modules.pullback z.V.source).map ((Scheme.Modules.pullback s).map θ.hom) ≫
          h =
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
          ((Scheme.Modules.pullback z.UB.source).map θ.hom) ≫ σB.hom ≫ h := by
    intro Z h
    simp only [← Category.assoc, natσ]
  have hkeyL : (((convAT.hom ≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map cAB.hom) ≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map cBB.inv) ≫
        convB.hom) ≫ cBT.hom = cAT.hom := by
    simp only [Category.assoc]
    exact hkey
  have hkey_assoc : ∀ {Z : (Spec (CommRingCat.of z.L)).Modules}
      (h : (Scheme.Modules.pullback z.T.source).obj Line[z.E] ⟶ Z),
      convAT.hom ≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map cAB.hom ≫
        (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map cBB.inv ≫
        convB.hom ≫ cBT.hom ≫ h = cAT.hom ≫ h := by
    intro Z h
    simp only [← Category.assoc, hkeyL]
  simp only [Functor.map_comp, Category.assoc]
  apply (cancel_epi (((Scheme.Modules.pullbackCongr hKL).app Line[A]).hom ≫
    ((Scheme.Modules.pullbackComp z.V.source (s ≫ r)).app Line[A]).inv)).1
  calc (((Scheme.Modules.pullbackCongr hKL).app Line[A]).hom ≫
          ((Scheme.Modules.pullbackComp z.V.source (s ≫ r)).app Line[A]).inv) ≫
          (Scheme.Modules.pullback z.V.source).map
            ((Scheme.Modules.pullbackComp s r).app Line[A]).inv ≫
          (Scheme.Modules.pullback z.V.source).map
            ((Scheme.Modules.pullback s).map θ.hom) ≫
          (Scheme.Modules.pullback z.V.source).map φ.hom =
        convAT.hom ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
            (((Scheme.Modules.pullbackCongr z.hAB).app Line[A]).hom ≫
              ((Scheme.Modules.pullbackComp z.UB.source r).app Line[A]).inv) ≫
          σA.hom ≫
          (Scheme.Modules.pullback z.V.source).map ((Scheme.Modules.pullback s).map θ.hom) ≫
          (Scheme.Modules.pullback z.V.source).map φ.hom := by simp only [Category.assoc, hC2_assoc]
    _ = convAT.hom ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
            (((Scheme.Modules.pullbackCongr z.hAB).app Line[A]).hom ≫
              ((Scheme.Modules.pullbackComp z.UB.source r).app Line[A]).inv) ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
            ((Scheme.Modules.pullback z.UB.source).map θ.hom) ≫ σB.hom ≫
          (Scheme.Modules.pullback z.V.source).map φ.hom := by simp only [Category.assoc, natσ_assoc]
    _ = convAT.hom ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map
            (cAB.hom ≫ cBB.inv ≫
              ((Scheme.Modules.pullbackCongr hIdM).app Line[B]).hom) ≫ σB.hom ≫
          (Scheme.Modules.pullback z.V.source).map φ.hom := by simp only [Category.assoc, hmap, hθ]
    _ = convAT.hom ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map cAB.hom ≫
          (Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap z.M z.L)))).map cBB.inv ≫
          convB.hom ≫ cBT.hom ≫ cDT.inv ≫
          ((Scheme.Modules.pullbackCongr hIdL).app Line[D]).hom := by simp only [Category.assoc, Functor.map_comp, hσB, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, hconvB, hφ]
    _ = cAT.hom ≫ cDT.inv ≫ ((Scheme.Modules.pullbackCongr hIdL).app Line[D]).hom := by simp only [Category.assoc, hkey_assoc]
    _ = (((Scheme.Modules.pullbackCongr hKL).app Line[A]).hom ≫
          ((Scheme.Modules.pullbackComp z.V.source (s ≫ r)).app Line[A]).inv) ≫
          (Scheme.Modules.pullback z.V.source).map ψ.hom := by simp only [Category.assoc, hψ]

end HodgeAtoms
