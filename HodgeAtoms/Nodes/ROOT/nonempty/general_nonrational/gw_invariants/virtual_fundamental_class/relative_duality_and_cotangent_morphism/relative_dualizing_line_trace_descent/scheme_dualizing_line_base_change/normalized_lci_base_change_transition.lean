module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.affine_comparison_data_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.affine_orientation_comparison_base_change
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Abstract pullback coherence transferring an affine ratio compatibility to equality of
the pulled-back transition square along `vL'`. -/
private lemma pullback_transition_of_affine_eq
    {AW AW' EW EW' SL SL' : Scheme.{u}}
    {kA : AW' ⟶ AW} {kE : EW' ⟶ EW} {r : EW ⟶ AW} {r' : EW' ⟶ AW'}
    {uL : SL ⟶ AW} {uL' : SL' ⟶ AW'} {vL : SL ⟶ EW} {vL' : SL' ⟶ EW'} {ρL : SL' ⟶ SL}
    (hk : r' ≫ kA = kE ≫ r)
    (hKL_sq : uL' ≫ kA = ρL ≫ uL)
    (hWE : vL' ≫ kE = ρL ≫ vL)
    (hr_src : uL = vL ≫ r)
    (hr'_src : uL' = vL' ≫ r')
    {M : AW.Modules} {M' : AW'.Modules} {N : EW.Modules} {N' : EW'.Modules}
    (θA : (Scheme.Modules.pullback kA).obj M ≅ M')
    (θE : (Scheme.Modules.pullback kE).obj N ≅ N')
    (τ : (Scheme.Modules.pullback r).obj M ≅ N)
    (τ' : (Scheme.Modules.pullback r').obj M' ≅ N')
    {ratioL : (Scheme.Modules.pullback uL).obj M ≅ (Scheme.Modules.pullback vL).obj N}
    {ratioL' : (Scheme.Modules.pullback uL').obj M' ≅ (Scheme.Modules.pullback vL').obj N'}
    (hτ_eq : (Scheme.Modules.pullbackCongr hr_src).app M ≪≫
        ((Scheme.Modules.pullbackComp vL r).app M).symm ≪≫
        (Scheme.Modules.pullback vL).mapIso τ = ratioL)
    (hτ'_eq : (Scheme.Modules.pullbackCongr hr'_src).app M' ≪≫
        ((Scheme.Modules.pullbackComp vL' r').app M').symm ≪≫
        (Scheme.Modules.pullback vL').mapIso τ' = ratioL')
    (hAff : (Scheme.Modules.pullback uL').mapIso θA ≪≫ ratioL' =
        (Scheme.Modules.pullbackComp uL' kA).app M ≪≫
          (Scheme.Modules.pullbackCongr hKL_sq).app M ≪≫
          ((Scheme.Modules.pullbackComp ρL uL).app M).symm ≪≫
          (Scheme.Modules.pullback ρL).mapIso ratioL ≪≫
          (Scheme.Modules.pullbackComp ρL vL).app N ≪≫
          (Scheme.Modules.pullbackCongr hWE.symm).app N ≪≫
          ((Scheme.Modules.pullbackComp vL' kE).app N).symm ≪≫
          (Scheme.Modules.pullback vL').mapIso θE) :
    (Scheme.Modules.pullback vL').map (((Scheme.Modules.pullback r').mapIso θA ≪≫ τ').hom) =
      (Scheme.Modules.pullback vL').map
        (((Scheme.Modules.pullbackComp r' kA).app M ≪≫
          (Scheme.Modules.pullbackCongr hk).app M ≪≫
          ((Scheme.Modules.pullbackComp kE r).app M).symm ≪≫
          (Scheme.Modules.pullback kE).mapIso τ ≪≫
          θE).hom) := by
  rw [← hτ_eq, ← hτ'_eq] at hAff
  have hAff_hom := congrArg Iso.hom hAff
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc] at hAff_hom
  have nL1 :
      (Scheme.Modules.pullback uL').map θA.hom ≫ (Scheme.Modules.pullbackCongr hr'_src).hom.app M' =
        (Scheme.Modules.pullbackCongr hr'_src).hom.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullback (vL' ≫ r')).map θA.hom :=
    (Scheme.Modules.pullbackCongr hr'_src).hom.naturality θA.hom
  have nL2 :
      (Scheme.Modules.pullback (vL' ≫ r')).map θA.hom ≫
          (Scheme.Modules.pullbackComp vL' r').inv.app M' =
        (Scheme.Modules.pullbackComp vL' r').inv.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullback vL').map ((Scheme.Modules.pullback r').map θA.hom) :=
    (Scheme.Modules.pullbackComp vL' r').inv.naturality θA.hom
  rw [reassoc_of% nL1, reassoc_of% nL2] at hAff_hom
  have nR1 :
      (Scheme.Modules.pullback ρL).map ((Scheme.Modules.pullback vL).map τ.hom) ≫
          (Scheme.Modules.pullbackComp ρL vL).hom.app N =
        (Scheme.Modules.pullbackComp ρL vL).hom.app ((Scheme.Modules.pullback r).obj M) ≫
          (Scheme.Modules.pullback (ρL ≫ vL)).map τ.hom :=
    (Scheme.Modules.pullbackComp ρL vL).hom.naturality τ.hom
  have nR2 :
      (Scheme.Modules.pullback (ρL ≫ vL)).map τ.hom ≫
          (Scheme.Modules.pullbackCongr hWE.symm).hom.app N =
        (Scheme.Modules.pullbackCongr hWE.symm).hom.app ((Scheme.Modules.pullback r).obj M) ≫
          (Scheme.Modules.pullback (vL' ≫ kE)).map τ.hom :=
    (Scheme.Modules.pullbackCongr hWE.symm).hom.naturality τ.hom
  have nR3 :
      (Scheme.Modules.pullback (vL' ≫ kE)).map τ.hom ≫
          (Scheme.Modules.pullbackComp vL' kE).inv.app N =
        (Scheme.Modules.pullbackComp vL' kE).inv.app ((Scheme.Modules.pullback r).obj M) ≫
          (Scheme.Modules.pullback vL').map ((Scheme.Modules.pullback kE).map τ.hom) :=
    (Scheme.Modules.pullbackComp vL' kE).inv.naturality τ.hom
  rw [reassoc_of% nR1, reassoc_of% nR2, reassoc_of% nR3] at hAff_hom
  have hCoh :
      (Scheme.Modules.pullbackCongr hr'_src).hom.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullbackComp vL' r').inv.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullback vL').map ((Scheme.Modules.pullbackComp r' kA).hom.app M) ≫
          (Scheme.Modules.pullback vL').map ((Scheme.Modules.pullbackCongr hk).hom.app M) ≫
          (Scheme.Modules.pullback vL').map ((Scheme.Modules.pullbackComp kE r).inv.app M) =
        (Scheme.Modules.pullbackComp uL' kA).hom.app M ≫
          (Scheme.Modules.pullbackCongr hKL_sq).hom.app M ≫
          (Scheme.Modules.pullbackComp ρL uL).inv.app M ≫
          (Scheme.Modules.pullback ρL).map ((Scheme.Modules.pullbackCongr hr_src).hom.app M) ≫
          (Scheme.Modules.pullback ρL).map ((Scheme.Modules.pullbackComp vL r).inv.app M) ≫
          (Scheme.Modules.pullbackComp ρL vL).hom.app ((Scheme.Modules.pullback r).obj M) ≫
          (Scheme.Modules.pullbackCongr hWE.symm).hom.app ((Scheme.Modules.pullback r).obj M) ≫
          (Scheme.Modules.pullbackComp vL' kE).inv.app ((Scheme.Modules.pullback r).obj M) := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp vL' kE).hom.app
      ((Scheme.Modules.pullback r).obj M) ≫
      (Scheme.Modules.pullbackComp (vL' ≫ kE) r).hom.app M)).1
    have collapseInv {X₀ Y₀ Z₀ W₀ : Scheme.{u}} (a : X₀ ⟶ Y₀) (b : Y₀ ⟶ Z₀) (c : Z₀ ⟶ W₀)
        (P : W₀.Modules) :
        (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).inv.app P) ≫
            (Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj P) ≫
            (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app P =
          (Scheme.Modules.pullbackComp a (b ≫ c)).hom.app P ≫
            eqToHom (by simp only [Category.assoc]) := by
      apply (cancel_epi ((Scheme.Modules.pullbackComp a (b ≫ c)).inv.app P)).1
      simp only [Scheme.Modules.pseudofunctor_associativity_app, Iso.inv_hom_id_app_assoc]
    have congrSecond {X₀ Y₀ Z₀ : Scheme.{u}} (a : X₀ ⟶ Y₀) {v w : Y₀ ⟶ Z₀} (hv : v = w)
        (P : Z₀.Modules) {Q : X₀.Modules} (m : (Scheme.Modules.pullback (a ≫ w)).obj P ⟶ Q) :
        (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr hv).hom.app P) ≫
            (Scheme.Modules.pullbackComp a w).hom.app P ≫ m =
          (Scheme.Modules.pullbackComp a v).hom.app P ≫ eqToHom (by rw [hv]) ≫ m := by
      subst hv
      simp [Scheme.Modules.pullbackCongr]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [collapseInv vL' kE r M,
      congrSecond vL' hk M,
      Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
      Iso.inv_hom_id_app_assoc,
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hr'_src kA]
    rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hWE.symm r,
      reassoc_of% collapseInv ρL vL r M,
      congrSecond ρL hr_src M,
      Iso.inv_hom_id_app_assoc]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have hFinal :
      (Scheme.Modules.pullbackCongr hr'_src).hom.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullbackComp vL' r').inv.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullback vL').map (((Scheme.Modules.pullback r').mapIso θA ≪≫ τ').hom) =
        (Scheme.Modules.pullbackCongr hr'_src).hom.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullbackComp vL' r').inv.app ((Scheme.Modules.pullback kA).obj M) ≫
          (Scheme.Modules.pullback vL').map
            (((Scheme.Modules.pullbackComp r' kA).app M ≪≫
              (Scheme.Modules.pullbackCongr hk).app M ≪≫
              ((Scheme.Modules.pullbackComp kE r).app M).symm ≪≫
              (Scheme.Modules.pullback kE).mapIso τ ≪≫
              θE).hom) := by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [hAff_hom, ← reassoc_of% hCoh]
  exact (cancel_epi ((Scheme.Modules.pullbackComp vL' r').inv.app
      ((Scheme.Modules.pullback kA).obj M))).mp
    ((cancel_epi ((Scheme.Modules.pullbackCongr hr'_src).hom.app
      ((Scheme.Modules.pullback kA).obj M))).mp hFinal)

/-- Normalized base-change comparisons of local determinant lines commute with
normalized étale chart-transition comparisons along a base-changed étale
refinement of lci charts. -/
@[blueprint "normalized_lci_base_change_transition"]
theorem normalizedLCIBaseChange_transition
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} [Flat f] {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hsq : IsPullback gC f' f g)
    (A E : LCICurveChart f) (A' E' : LCICurveChart f')
    (kA : A'.W ⟶ A.W) (lA : A'.P ⟶ A.P) (hdA : A.d = A'.d)
    (heA : IsPullback kA A'.e A.e gC) (hlA : IsPullback lA A'.p A.p g)
    (hiA : IsPullback kA A'.i A.i lA)
    (kE : E'.W ⟶ E.W) (lE : E'.P ⟶ E.P) (hdE : E.d = E'.d)
    (heE : IsPullback kE E'.e E.e gC) (hlE : IsPullback lE E'.p E.p g)
    (hiE : IsPullback kE E'.i E.i lE)
    (r : E.W ⟶ A.W) (r' : E'.W ⟶ A'.W) [Etale r] [Etale r']
    (hr : r ≫ A.e = E.e) (hr' : r' ≫ A'.e = E'.e) (hk : r' ≫ kA = kE ≫ r)
    (θA : (Scheme.Modules.pullback kA).obj Line[A] ≅ Line[A'])
    (hθA : IsNormalizedLCIBaseChange g kA lA hdA θA)
    (θE : (Scheme.Modules.pullback kE).obj Line[E] ≅ Line[E'])
    (hθE : IsNormalizedLCIBaseChange g kE lE hdE θE)
    (τ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[E])
    (hτ : IsNormalizedLCIChartComparison r hr τ)
    (τ' : (Scheme.Modules.pullback r').obj Line[A'] ≅ Line[E'])
    (hτ' : IsNormalizedLCIChartComparison r' hr' τ') :
    (Scheme.Modules.pullback r').mapIso θA ≪≫ τ' =
      (Scheme.Modules.pullbackComp r' kA).app Line[A] ≪≫
        (Scheme.Modules.pullbackCongr hk).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp kE r).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback kE).mapIso τ ≪≫
        θE := by
  classical
  apply Iso.ext
  apply hom_ext_of_pullback_eq_on_cover
  intro x
  let z : ChartComparisonAffineLocalData A E r hr (kE x) :=
    (chartComparisonAffineLocalData_cover f A E r hr (kE x)).some
  letI := z.commRingR
  letI := z.commRingK
  letI := z.commRingL
  letI := z.algebraRK
  letI := z.algebraRL
  letI := z.algebraKL
  letI := z.scalarTower
  letI := z.etaleKL
  letI := z.baseOpen
  letI := z.etaleS
  obtain ⟨R', K', L', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    aS', _, D', kD, lD, s', _, U', V', T', φU, φV, φT, liftU', liftV',
    hdD, _heD, _hlD, _hiD, hs', _hks, hS, hPA, hWA, hPE, hWE, hPD, hWD,
    hv', hr'_src, hliftU, hliftV, hx⟩ :=
    chartComparisonAffineLocalData_baseChange hsq A E A' E'
      kA lA hdA heA hlA hiA kE lE hdE heE hlE hiE r r' hr hr' hk x z
  refine ⟨Spec (CommRingCat.of L'), V'.source, V'.sourceOpen, hx, ?_⟩
  rw [IsNormalizedLCIChartComparison_eq] at hτ hτ'
  have hτ_raw := hτ z.U z.V z.D z.T z.s z.hs z.hv z.hr_source z.liftU z.liftV
  have hτ'_raw := hτ' U' V' D' T' s' hs' hv' hr'_src liftU' liftV'
  let ρL := Spec.map (CommRingCat.ofHom (algebraMap z.L L'))
  let hId : Spec.map (CommRingCat.ofHom (algebraMap z.L z.L)) ≫ z.V.source = z.V.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of z.L)) ≫ z.V.source = z.V.source
    simp
  let hId' : Spec.map (CommRingCat.ofHom (algebraMap L' L')) ≫ V'.source = V'.source := by
    rw [Algebra.algebraMap_self]
    change Spec.map (𝟙 (CommRingCat.of L')) ≫ V'.source = V'.source
    simp
  let hUT : Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source =
      z.T.source ≫ (z.s ≫ r) := by
    rw [← Category.assoc, z.hv, z.hr_source]
  let hU'T' : Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source =
      T'.source ≫ (s' ≫ r') := by
    rw [← Category.assoc, hv', hr'_src]
  have hτ_eq :
      (Scheme.Modules.pullbackCongr z.hr_source).app Line[A] ≪≫
          ((Scheme.Modules.pullbackComp z.V.source r).app Line[A]).symm ≪≫
          (Scheme.Modules.pullback z.V.source).mapIso τ =
        affCompTheta z.U z.T (z.s ≫ r) hUT z.liftU ≪≫
          (affCompTheta z.V z.T z.s (hId.trans z.hv.symm) z.liftV).symm ≪≫
          (Scheme.Modules.pullbackCongr hId).app Line[E] := by
    rw [← inline_choose_eq_affCompTheta z.U z.T (z.s ≫ r) hUT z.liftU,
        ← inline_choose_eq_affCompTheta z.V z.T z.s (hId.trans z.hv.symm) z.liftV]
    exact hτ_raw
  have hτ'_eq :
      (Scheme.Modules.pullbackCongr hr'_src).app Line[A'] ≪≫
          ((Scheme.Modules.pullbackComp V'.source r').app Line[A']).symm ≪≫
          (Scheme.Modules.pullback V'.source).mapIso τ' =
        affCompTheta U' T' (s' ≫ r') hU'T' liftU' ≪≫
          (affCompTheta V' T' s' (hId'.trans hv'.symm) liftV').symm ≪≫
          (Scheme.Modules.pullbackCongr hId').app Line[E'] := by
    rw [← inline_choose_eq_affCompTheta U' T' (s' ≫ r') hU'T' liftU',
        ← inline_choose_eq_affCompTheta V' T' s' (hId'.trans hv'.symm) liftV']
    exact hτ'_raw
  have hAff := affCompTheta_ratio_baseChange A E z.D A' E' D'
    kA lA hdA kE lE hdE kD lD hdD r r' z.s s' θA hθA θE hθE
    z.U z.V z.T U' V' T' φU φV φT z.liftU z.liftV liftU' liftV'
    hS hPA hWA hPE hWE hPD hWD z.hv hv' z.hr_source hr'_src hliftU hliftV
  dsimp only at hAff
  have hKL_sq : (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ U'.source) ≫ kA =
      ρL ≫ (Spec.map (CommRingCat.ofHom (algebraMap z.K z.L)) ≫ z.U.source) := by
    rw [Category.assoc, hWA, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext a
    simp [← IsScalarTower.algebraMap_apply]
  exact pullback_transition_of_affine_eq hk hKL_sq hWE z.hr_source hr'_src
    θA θE τ τ' hτ_eq hτ'_eq hAff

end HodgeAtoms
