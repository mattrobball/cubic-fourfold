module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_sigma_affine_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_complex_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_base_change_lid

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On an affine presentation, the identity chart's differential identification
is the determinant description of its non base changed cotangent complex. -/
@[blueprint "HodgeAtoms.identity_chart_sigma_formula"]
theorem identity_chart_sigma_formula {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] [Nontrivial K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (hUsmooth : Algebra.Smooth R K) :
    let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
    let UI := smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dQ := ModuleCat.ofHom UI.extension.cotangentComplex
    let T := HomologicalComplex.double dQ hRel
    letI : SmoothOfRelativeDimension IA.d IA.p := IA.smooth
    letI : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
    letI : Algebra.Smooth R UI.extension.Ring := UI.smooth
    letI : IsOpenImmersion UI.source := UI.sourceOpen
    letI : IsOpenImmersion UI.ambient := UI.ambientOpen
    letI : IsClosedImmersion IA.i := IA.regular.1
    letI : Algebra.Smooth R K := hUsmooth
    letI : IsIso ((Scheme.Modules.pullbackId A.W).inv.app
        (schemeDifferentialPair (A.e ≫ f)).1) := NatIso.inv_app_isIso _ _
    let G := Scheme.Modules.pullback UI.source
    let F := tilde.functor (CommRingCat.of K)
    let chartI := affineChartCotangentFactors IA.p base UI.extension UI.ambient UI.source
      UI.overBase UI.cartesian
    let eE := chartI.1.exists.choose
    let eN := chartI.2.choose_spec.exists.choose
    let eQ := G.mapIso (asIso ((Scheme.Modules.pullbackId A.W).inv.app
      (schemeDifferentialPair (A.e ≫ f)).1)) ≪≫ chartI.1.exists.choose
    let eW : UI.extension.CotangentSpace ≃ₗ[K] T.X 0 :=
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).toLinearEquiv.symm
    ∀ [Module.FinitePresentation K ((T.X (-1)).exteriorPower (IA.d - 1))]
      [((Scheme.Modules.pullback IA.i).obj
        ((PresheafOfModules.sheafification (𝟙 IA.P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat IA.p.base).homEquiv
              S.sheaf IA.P.sheaf).symm ⟨IA.p.c⟩).hom))).IsQuasicoherent]
      [(IA.i.conormal.obj).IsQuasicoherent]
      [((SheafOfModules.exteriorPower IA.W.sheaf IA.d).obj
        ((Scheme.Modules.pullback IA.i).obj
          ((PresheafOfModules.sheafification (𝟙 IA.P.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat IA.p.base).homEquiv
                S.sheaf IA.P.sheaf).symm ⟨IA.p.c⟩).hom)))).IsQuasicoherent]
      [((SheafOfModules.exteriorPower IA.W.sheaf (IA.d - 1)).obj
        IA.i.conormal.obj).IsFinitePresentation],
      let zeroGen := ιMulti K 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid K (⋀[K]^1 UI.extension.CotangentSpace)).toLinearMap.comp
        (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap)
          (LinearMap.applyₗ (R := K) (M₂ := K) zeroGen))
      let β := affineLocalDeterminantTildeIso IA.p IA.i IA.d IA.regular IA.positive
        IA.conormalRank UI.source (T.X 0) (T.X (-1))
        (eE ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm)
        (eN ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm)
      G.map (Classical.choose (smoothChart_wedge_data f IA hA)).hom ≫
          (eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁
            (ModuleCat.of K UI.extension.CotangentSpace))).symm).hom =
        β.hom ≫ F.map (ModuleCat.ofHom out) := by
  letI : SmoothOfRelativeDimension (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).d (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).p := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).smooth
  letI : Algebra.Smooth R (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).extension.Ring := (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).smooth
  letI : IsOpenImmersion (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).source := (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).sourceOpen
  letI : IsOpenImmersion (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).ambient := (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).ambientOpen
  letI : IsClosedImmersion (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).i := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).regular.1
  letI : Algebra.Smooth R K := hUsmooth
  -- The identity chart: its comparison with the non base changed complex.
  let φII : (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).extension.Hom (Algebra.Extension.self R K) := extension_to_self (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).extension
  have hvVT : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).source =
      (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).source ≫ 𝟙 (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).W := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp,
      Category.comp_id]
  have hA' := theta_identity_complex_iso f A hA U hUsmooth
  dsimp only at hA'
  obtain ⟨m, hm0, hmm1, hminv0, hminvm1⟩ := hA'
  have hA'' := theta_identity_complex_iso_comp f A hA U hUsmooth m hminv0 hminvm1
  dsimp only at hA''
  obtain ⟨hisCompVT, hmsurj0, hmsurj1⟩ := hA''
  have hIcompVT := affine_orientation_comparison
    (R := R) (B := K) (B' := K) (S := S) (W := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).W) (W' := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).W) (P := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).P) (Q := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).P)
    base (𝟙 (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).W) (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).p (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).p (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).d (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).d (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).positive (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).positive (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).i (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).i (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).regular (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).regular
    (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).conormalRank (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).conormalRank (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).source (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).source hvVT (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).extension (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).extension
    (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).ambient (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).ambient (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).overBase (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).overBase (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).cartesian (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).cartesian φII
  obtain ⟨hCPv, hCQv, hEP₀I, hEP₁I, hEQ₀I, hEQ₁I, hExt₀I, hExt₁I, hFP₀I, hFP₁I⟩ := hIcompVT.1
  intro IA UI hRel dQ T G F chartI eE eN eQ eW _ _ _ _ _ zeroGen out β
  letI : SmoothOfRelativeDimension A.d A.p := A.smooth
  letI : SmoothOfRelativeDimension IA.d IA.p := IA.smooth
  haveI : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
  letI : Algebra.Smooth R U.extension.Ring := U.smooth
  letI : Algebra.Smooth R UI.extension.Ring := UI.smooth
  letI : IsOpenImmersion U.source := U.sourceOpen
  letI : IsOpenImmersion U.ambient := U.ambientOpen
  letI : IsOpenImmersion UI.source := UI.sourceOpen
  letI : IsOpenImmersion UI.ambient := UI.ambientOpen
  letI : IsClosedImmersion IA.i := IA.regular.1
  letI : Algebra.Smooth R K := hUsmooth
  have hId : UI.source = Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ UI.source := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  let CPv := HomologicalComplex.double
    (ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange K)) hRel
  haveI : Module.Finite K (CPv.X (-1)) := hCPv.finite₁
  haveI : Module.Projective K (CPv.X (-1)) := hCPv.projective₁
  haveI : Module.FinitePresentation K ((CPv.X (-1)).exteriorPower (IA.d - 1)) :=
    Module.finitePresentation_of_projective K (⋀[K]^(IA.d - 1) (CPv.X (-1)))
  haveI := hEP₀I
  haveI := hEP₁I
  haveI := hExt₀I
  haveI := hFP₀I
  have hg₂I : m.inv.f 0 ≫ (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
      (HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange K)) hRel (by decide)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map
          (extension_to_self UI.extension)).liftBaseChange K) :=
    (Iso.inv_comp_eq _).1 hisCompVT.2
  have hIform := smooth_sigma_affine_formula f IA hA UI hUsmooth hCPv hCQv m.inv
    hmsurj0 hmsurj1 hg₂I
  have hαI' := affine_det_tilde_self_base_change_lid IA.p IA.i IA.d IA.regular IA.positive
    IA.conormalRank UI.source (ModuleCat.of K UI.extension.CotangentSpace)
    (ModuleCat.of K UI.extension.Cotangent) (CPv.X 0) (CPv.X (-1)) eE eN
    (HomologicalComplex.doubleXIso₁
      (ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange K)) hRel (by decide))
    (HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange K)) hRel) hId
  let dPv := ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange K)
  let u₀ : T.X 0 ≅ CPv.X 0 :=
    (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)) ≪≫
      (TensorProduct.lid K UI.extension.CotangentSpace).symm.toModuleIso ≪≫
      (HomologicalComplex.doubleXIso₁ dPv hRel (by decide)).symm
  let u₁ : T.X (-1) ≅ CPv.X (-1) :=
    (HomologicalComplex.doubleXIso₀ dQ hRel) ≪≫
      (TensorProduct.lid K UI.extension.Cotangent).symm.toModuleIso ≪≫
      (HomologicalComplex.doubleXIso₀ dPv hRel).symm
  haveI : Module.Finite K (T.X (-1)) := hCQv.finite₁
  haveI : Module.Projective K (T.X (-1)) := hCQv.projective₁
  have hc := affineLocalDeterminantTildeIso_congr IA.p IA.i IA.d IA.regular IA.positive
    IA.conormalRank UI.source (T.X 0) (T.X (-1)) (CPv.X 0) (CPv.X (-1))
    (eE ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm)
    (eN ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm) u₀ u₁
  have ht₀ := tilde_iso_trans_change (K := K) (N := ModuleCat.of K (K ⊗[K] UI.extension.CotangentSpace))
    eE (HomologicalComplex.doubleXIso₁ dQ hRel (by decide))
    (TensorProduct.lid K UI.extension.CotangentSpace).symm
    (HomologicalComplex.doubleXIso₁ dPv hRel (by decide))
  have ht₁ := tilde_iso_trans_change (K := K) (N := ModuleCat.of K (K ⊗[K] UI.extension.Cotangent))
    eN (HomologicalComplex.doubleXIso₀ dQ hRel)
    (TensorProduct.lid K UI.extension.Cotangent).symm
    (HomologicalComplex.doubleXIso₀ dPv hRel)
  have hlam := (congrArg₂ (fun a b => affineLocalDeterminantTildeIso IA.p IA.i IA.d IA.regular
    IA.positive IA.conormalRank UI.source (CPv.X 0) (CPv.X (-1)) a b) ht₀ ht₁).trans hc
  have hu₀ : u₀ = HomologicalComplex.Hom.isoApp m 0 := by
    apply Iso.ext
    rw [HomologicalComplex.Hom.isoApp_hom, hm0]
    rfl
  have hu₁ : u₁ = HomologicalComplex.Hom.isoApp m (-1) := by
    apply Iso.ext
    rw [HomologicalComplex.Hom.isoApp_hom, hmm1]
    rfl
  have hdet : affineSurjectiveTwoTermDetIso hCPv hCQv m.inv hmsurj0 hmsurj1 =
      (TensorProduct.congr (u₀.toLinearEquiv.exteriorPower IA.d)
        ((u₁.toLinearEquiv.exteriorPower (IA.d - 1)).symm.dualMap)).symm := by
    have h := affineSurjectiveTwoTermDetIso_of_iso hCPv hCQv m.symm hmsurj0 hmsurj1
    have h0 : HomologicalComplex.Hom.isoApp m.symm 0 = u₀.symm := by
      rw [hu₀]
      exact Iso.ext rfl
    have h1 : HomologicalComplex.Hom.isoApp m.symm (-1) = u₁.symm := by
      rw [hu₁]
      exact Iso.ext rfl
    rw [h0, h1] at h
    exact h.trans (LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ => rfl))
  refine hIform.trans ?_
  refine (congrArg (· ≫ _) (congrArg Iso.hom hlam)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact tilde_map_cancel_inverse _ _ hdet _

end HodgeAtoms
