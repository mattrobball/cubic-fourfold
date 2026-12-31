module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_sigma_affine_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.theta_identity_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_sigma_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.aff_comp_theta_surjective_spec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.chart_square_glue

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- On one affine presentation of a smooth chart, the normalized comparison
to the identity chart composed with the identity chart's differential
identification is the pullback-identity transport of the chart's own
identification. -/
@[blueprint "HodgeAtoms.theta_identity_affine_square"]
theorem theta_identity_affine_square {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] [Nontrivial K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (hUsmooth : Algebra.Smooth R K) :
    let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
    let θ := (local_orientation_comparison_exists f A IA (𝟙 A.W)
      (Category.id_comp A.e)).exists.choose
    (Scheme.Modules.pullback U.source).map θ.hom ≫
        (Scheme.Modules.pullback U.source).map
          (Classical.choose (smoothChart_wedge_data f IA hA)).hom =
      (Scheme.Modules.pullback U.source).map ((Scheme.Modules.pullbackId A.W).hom.app
        (localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank)) ≫
        (Scheme.Modules.pullback U.source).map
          (Classical.choose (smoothChart_wedge_data f A hA)).hom := by
  intro IA θ
  let hsmA := smoothChart_structural_smooth f A hA
  let UI := smooth_identity_presentation A hsmA U hUsmooth
  letI : SmoothOfRelativeDimension A.d A.p := A.smooth
  letI : SmoothOfRelativeDimension IA.d IA.p := IA.smooth
  letI : Algebra.Smooth R U.extension.Ring := U.smooth
  letI : Algebra.Smooth R UI.extension.Ring := UI.smooth
  letI : IsOpenImmersion U.source := U.sourceOpen
  letI : IsOpenImmersion U.ambient := U.ambientOpen
  letI : IsOpenImmersion UI.source := UI.sourceOpen
  letI : IsOpenImmersion UI.ambient := UI.ambientOpen
  letI : IsClosedImmersion A.i := A.regular.1
  letI : IsClosedImmersion IA.i := IA.regular.1
  letI : Algebra.Smooth R K := hUsmooth
  letI : IsIso ((Scheme.Modules.pullbackId A.W).inv.app
      (schemeDifferentialPair (A.e ≫ f)).1) := NatIso.inv_app_isIso _ _
  let φI : U.extension.Hom UI.extension := extension_to_self U.extension
  have hIsurj := extension_to_self_termwise_surjective U.extension
  have hvI : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source =
      UI.source ≫ 𝟙 A.W := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    change U.source = U.source ≫ 𝟙 A.W
    exact (Category.comp_id U.source).symm
  have hId : U.source = Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  have hIcomp := affine_orientation_comparison
    (R := R) (B := K) (B' := K) (S := S) (W := A.W) (W' := IA.W) (P := A.P) (Q := IA.P)
    base (𝟙 A.W) A.p IA.p A.d IA.d A.positive IA.positive A.i IA.i A.regular IA.regular
    A.conormalRank IA.conormalRank U.source UI.source hvI U.extension UI.extension U.ambient
    UI.ambient U.overBase UI.overBase U.cartesian UI.cartesian φI
  obtain ⟨hCP, hCQ, hEP₀, hEP₁, hEQ₀, hEQ₁, hExt₀, hExt₁, hFP₀, hFP₁⟩ := hIcomp.1
  have hsecond := @hIcomp.2 hCP hCQ hEP₀ hEP₁ hEQ₀ hEQ₁ hExt₀ hExt₁ hFP₀ hFP₁
  obtain ⟨⟨g, hg, hquasi, hroof⟩, hnorm⟩ := hsecond
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange K)
  let dQ := ModuleCat.ofHom UI.extension.cotangentComplex
  let CP := HomologicalComplex.double dP hRel
  have hs₁ : Function.Surjective ((Algebra.Extension.Cotangent.map φI).liftBaseChange K) := by
    intro y
    obtain ⟨x, hx⟩ := hIsurj.1 y
    exact ⟨1 ⊗ₜ[K] x, (LinearMap.liftBaseChange_one_tmul K _ x).trans hx⟩
  have hs₀ : Function.Surjective ((Algebra.Extension.CotangentSpace.map φI).liftBaseChange K) := by
    intro y
    obtain ⟨x, hx⟩ := hIsurj.2 y
    exact ⟨1 ⊗ₜ[K] x, (LinearMap.liftBaseChange_one_tmul K _ x).trans hx⟩
  have hg₁ : Function.Surjective (g.f (-1)).hom := by
    apply surjective_of_iso_conjugate (HomologicalComplex.doubleXIso₀ dP hRel)
      (HomologicalComplex.doubleXIso₀ dQ hRel) _ _ hg.1
    exact hs₁
  have hg₀ : Function.Surjective (g.f 0).hom := by
    apply surjective_of_iso_conjugate (HomologicalComplex.doubleXIso₁ dP hRel (by decide))
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)) _ _ hg.2
    exact hs₀
  letI : QuasiIso g := hquasi
  have hg₂ : g.f 0 ≫ (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φI).liftBaseChange K) := by
    apply (cancel_epi (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hg.2
  have hisComp : (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ g.f (-1) ≫
        (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
      ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φI).liftBaseChange K) ∧
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ g.f 0 ≫
        (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φI).liftBaseChange K) := by
    refine ⟨hg.1, ?_⟩
    rw [hg₂, Iso.inv_hom_id_assoc]
  haveI := hEP₀
  haveI := hEP₁
  haveI := hEQ₀
  haveI := hEQ₁
  haveI := hExt₀
  haveI := hExt₁
  haveI := hFP₀
  haveI := hFP₁
  haveI : Module.Finite K (CP.X (-1)) := hCP.finite₁
  haveI : Module.Projective K (CP.X (-1)) := hCP.projective₁
  haveI : Module.FinitePresentation K
      ((CP.X (-1)).exteriorPower (A.d - 1)) :=
    Module.finitePresentation_of_projective K
      (⋀[K]^(A.d - 1) (CP.X (-1)))
  have hAform := smooth_sigma_affine_formula f A hA U hUsmooth hCP hCQ g hg₀ hg₁ hg₂
  -- The normalized comparison on the presentation.
  have hs_id₀ : Function.Surjective ((𝟙 CP : CP ⟶ CP).f 0).hom := fun x => ⟨x, rfl⟩
  have hs_id₁ : Function.Surjective ((𝟙 CP : CP ⟶ CP).f (-1)).hom := fun x => ⟨x, rfl⟩
  have hr₀ : A.d = 0 + A.d ∧ A.d = (A.d - 1) + IA.d := by
    change A.d = 0 + A.d ∧ A.d = (A.d - 1) + 1
    have hp := A.positive
    omega
  have hr₁ : A.d - 1 = 0 + (A.d - 1) ∧ A.d - 1 = (A.d - 1) + (IA.d - 1) := by
    change A.d - 1 = 0 + (A.d - 1) ∧ A.d - 1 = (A.d - 1) + (1 - 1)
    omega
  have hH : Homotopy ((𝟙 CP) ≫ g) g := by
    rw [Category.id_comp]
  have hspec := affCompTheta_spec U UI (𝟙 A.W) hvI φI hCP hCQ φI g CP A.d (A.d - 1)
    hCP 0 (A.d - 1) hr₀ hr₁ (𝟙 CP) g hs_id₀ hs_id₁ hg₀ hg₁ hisComp hH
  have hdet : affineTwoTermDetIso hCP hCQ hCP (𝟙 CP) g hs_id₀ hs_id₁ hg₀ hg₁ =
      affineSurjectiveTwoTermDetIso hCP hCQ g hg₀ hg₁ := by
    rw [affineTwoTermDetIso_eq, affineSurjectiveTwoTermDetIso_id]
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_trans]
  rw [hdet] at hspec
  have hθ1 := iso_eq_of_trans_eq _ _ _ _ (theta_to_identity_pullback_eq f A hA U hUsmooth)
  -- Both sides in the affine descriptions.
  haveI : Module.FinitePresentation K
      (((HomologicalComplex.double dQ hRel).X (-1)).exteriorPower (IA.d - 1)) := by
    haveI : Module.Finite K ((HomologicalComplex.double dQ hRel).X (-1)) := hCQ.finite₁
    haveI : Module.Projective K ((HomologicalComplex.double dQ hRel).X (-1)) := hCQ.projective₁
    exact Module.finitePresentation_of_projective K
      (⋀[K]^(IA.d - 1) ((HomologicalComplex.double dQ hRel).X (-1)))
  have hIform := identity_chart_sigma_formula f A hA U hUsmooth
  haveI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
  haveI : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
  let chartA := affineChartCotangentFactors A.p base U.extension U.ambient U.source
    U.overBase U.cartesian
  have hαA := affine_det_tilde_self_base_change_lid A.p A.i A.d A.regular A.positive
    A.conormalRank U.source (ModuleCat.of K U.extension.CotangentSpace)
    (ModuleCat.of K U.extension.Cotangent) (CP.X 0) (CP.X (-1))
    chartA.1.exists.choose chartA.2.choose_spec.exists.choose
    (HomologicalComplex.doubleXIso₁ dP hRel (by decide))
    (HomologicalComplex.doubleXIso₀ dP hRel) hId
  rw [hαA] at hspec
  dsimp only at hspec hθ1 hIform hAform
  let L := localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank
  let F : ModuleCat.{u} K ⥤ (Spec (CommRingCat.of K)).Modules :=
    tilde.functor (CommRingCat.of K)
  let TQ := HomologicalComplex.double dQ hRel
  let chartI := affineChartCotangentFactors IA.p base UI.extension UI.ambient UI.source
    UI.overBase UI.cartesian
  let eQ : (Scheme.Modules.pullback UI.source).obj
      (schemeDifferentialPair (A.e ≫ f)).1 ≅
      F.obj (ModuleCat.of K UI.extension.CotangentSpace) :=
    (Scheme.Modules.pullback UI.source).mapIso
        (asIso ((Scheme.Modules.pullbackId A.W).inv.app
          (schemeDifferentialPair (A.e ≫ f)).1)) ≪≫
      chartI.1.exists.choose
  let om := eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁
    (ModuleCat.of K UI.extension.CotangentSpace))).symm
  let eW : UI.extension.CotangentSpace ≃ₗ[K] TQ.X 0 :=
    (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).toLinearEquiv.symm
  let zeroGen := ιMulti K 0 (fun _ => (0 : TQ.X (-1)))
  let out := (TensorProduct.rid K (⋀[K]^1 UI.extension.CotangentSpace)).toLinearMap.comp
    (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap)
      (LinearMap.applyₗ (R := K) (M₂ := K) zeroGen))
  let Pdet := ModuleCat.of K
    ((⋀[K]^A.d (CP.X 0)) ⊗[K] Module.Dual K (⋀[K]^(A.d - 1) (CP.X (-1))))
  let Qdet := ModuleCat.of K
    ((⋀[K]^IA.d ((HomologicalComplex.double dQ hRel).X 0)) ⊗[K]
      Module.Dual K (⋀[K]^(IA.d - 1) ((HomologicalComplex.double dQ hRel).X (-1))))
  let Qmod := ModuleCat.of K (⋀[K]^1 UI.extension.CotangentSpace)
  let eDet : Pdet ≅ Qdet :=
    (affineSurjectiveTwoTermDetIso hCP hCQ g hg₀ hg₁).toModuleIso
  let outHom : Qdet ⟶ Qmod := ModuleCat.ofHom out
  let dIso : F.obj Pdet ≅ F.obj Qdet := F.mapIso eDet
  let kI : F.obj Qdet ⟶ F.obj Qmod := F.map outHom
  let kA : F.obj Pdet ⟶ F.obj Qmod := F.map (eDet.hom ≫ outHom)
  let lam := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive
    A.conormalRank U.source (CP.X 0) (CP.X (-1))
    (chartA.1.exists.choose ≪≫ F.mapIso
      (((TensorProduct.lid K U.extension.CotangentSpace).symm ≪≫ₗ
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm).toModuleIso))
    (chartA.2.choose_spec.exists.choose ≪≫ F.mapIso
      (((TensorProduct.lid K U.extension.Cotangent).symm ≪≫ₗ
        (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm).toModuleIso))
  let beta := affineLocalDeterminantTildeIso IA.p IA.i IA.d IA.regular IA.positive
    IA.conormalRank UI.source (TQ.X 0) (TQ.X (-1))
    (chartI.1.exists.choose ≪≫ F.mapIso
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm)
    (chartI.2.choose_spec.exists.choose ≪≫ F.mapIso
      (HomologicalComplex.doubleXIso₀ dQ hRel).symm)
  have hd : dIso.hom ≫ kI = kA := by
    change (F.mapIso eDet).hom ≫ F.map outHom = F.map (eDet.hom ≫ outHom)
    rw [Functor.mapIso_hom, Functor.map_comp]
  refine chart_square_glue_pullback
    (v := UI.source)
    (u' := Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source)
    (M := L)
    (h₁ := hvI) (h₂ := hId)
    (θ := (Scheme.Modules.pullback UI.source).mapIso θ)
    (aff := affCompTheta U UI (𝟙 A.W) hvI φI)
    (lam := lam) (d := dIso) (β := beta)
    (sI := (Scheme.Modules.pullback UI.source).map
      (Classical.choose (smoothChart_wedge_data f IA hA)).hom)
    (sA := (Scheme.Modules.pullback UI.source).map
      (Classical.choose (smoothChart_wedge_data f A hA)).hom)
    (om := om) (kI := kI) (kA := kA)
    (hθ := hθ1) (haff := hspec) (hI := hIform) (hd := hd) (hA := hAform)

end HodgeAtoms
