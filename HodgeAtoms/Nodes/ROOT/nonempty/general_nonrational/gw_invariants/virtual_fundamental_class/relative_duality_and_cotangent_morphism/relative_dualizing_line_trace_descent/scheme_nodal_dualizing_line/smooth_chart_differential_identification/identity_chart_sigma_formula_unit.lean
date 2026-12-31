module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_sigma_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- On an affine presentation, the identity chart's differential identification,
written directly with the presentation's cotangent complex modules, is the
determinant tilde identification followed by the elementary contraction at the
zero conormal class. -/
@[blueprint "HodgeAtoms.identity_chart_sigma_formula_unit"]
theorem identity_chart_sigma_formula_unit {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] [Nontrivial K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (hUsmooth : Algebra.Smooth R K) :
    let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
    let UI := smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth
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
      (schemeDifferentialPair (A.e ≫ f)).1)) ≪≫ eE
    let Qmod := ModuleCat.of K (⋀[K]^1 UI.extension.CotangentSpace)
    ∀ [Module.FinitePresentation K ((ModuleCat.of K UI.extension.Cotangent).exteriorPower (IA.d - 1))]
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
      let M := ModuleCat.of K UI.extension.CotangentSpace
      let N := ModuleCat.of K UI.extension.Cotangent
      let β := affineLocalDeterminantTildeIso IA.p IA.i IA.d IA.regular IA.positive
        IA.conormalRank UI.source M N eE eN
      let out := (TensorProduct.rid K (⋀[K]^IA.d UI.extension.CotangentSpace)).toLinearMap.comp
        (TensorProduct.map LinearMap.id
          (LinearMap.applyₗ (R := K) (M₂ := K)
            (ιMulti K (IA.d - 1) (fun _ => (0 : UI.extension.Cotangent)))))
      G.map (Classical.choose (smoothChart_wedge_data f IA hA)).hom ≫
          (eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ M)).symm).hom =
        β.hom ≫ F.map (ModuleCat.ofHom out) := by
  letI : SmoothOfRelativeDimension (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).d (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).p := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).smooth
  letI : Algebra.Smooth R (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).extension.Ring := (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).smooth
  letI : IsOpenImmersion (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).source := (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).sourceOpen
  letI : IsOpenImmersion (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).ambient := (smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth).ambientOpen
  letI : IsClosedImmersion (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).i := (smooth_identity_chart A (smoothChart_structural_smooth f A hA)).regular.1
  letI : Algebra.Smooth R K := hUsmooth
  intro IA UI G F chartI eE eN eQ Qmod hFP hEP0 hEP1 hExt hFPc M N β out
  haveI hFPN : Module.FinitePresentation K (↑(N.exteriorPower (IA.d - 1))) := by
    simpa only [N] using hFP
  haveI hFPN' : Module.FinitePresentation K (↥(⋀[K]^(IA.d - 1) ↑N)) := hFPN
  haveI := hEP0
  haveI := hEP1
  haveI := hExt
  haveI := hFPc
  letI : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  let dQ := ModuleCat.ofHom UI.extension.cotangentComplex
  let T := HomologicalComplex.double dQ hRel
  let u₀ : M ≅ T.X 0 :=
    (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm
  let u₁ : N ≅ T.X (-1) :=
    (HomologicalComplex.doubleXIso₀ dQ hRel).symm
  haveI : Module.FinitePresentation K (↑((T.X (-1)).exteriorPower (IA.d - 1))) :=
    Module.FinitePresentation.of_equiv (u₁.toLinearEquiv.exteriorPower (IA.d - 1))
  let hI := identity_chart_sigma_formula f A hA U hUsmooth
  dsimp only at hI
  have hβ := affineLocalDeterminantTildeIso_congr IA.p IA.i IA.d IA.regular IA.positive
    IA.conormalRank UI.source M N (T.X 0) (T.X (-1)) eE eN u₀ u₁
  dsimp only at hβ
  let eW : UI.extension.CotangentSpace ≃ₗ[K] T.X 0 :=
    (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).toLinearEquiv.symm
  let outT : (⋀[K]^IA.d (T.X 0)) ⊗[K]
      Module.Dual K (⋀[K]^(IA.d - 1) (T.X (-1))) →ₗ[K]
      (⋀[K]^IA.d UI.extension.CotangentSpace) :=
    let rid := (TensorProduct.rid K (⋀[K]^IA.d UI.extension.CotangentSpace)).toLinearMap
    let ev := LinearMap.applyₗ (R := K) (M₂ := K)
      (ιMulti K (IA.d - 1) (fun _ => (0 : T.X (-1))))
    rid.comp (TensorProduct.map (eW.exteriorPower IA.d).symm.toLinearMap ev)
  have hlin :
      outT.comp (TensorProduct.map (u₀.toLinearEquiv.exteriorPower IA.d).toLinearMap
        ((u₁.toLinearEquiv.exteriorPower (IA.d - 1)).symm.dualMap).toLinearMap) = out := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z ψ =>
      let zeroT := ιMulti K (IA.d - 1) (fun _ => (0 : T.X (-1)))
      let zeroN := ιMulti K (IA.d - 1) (fun _ => (0 : UI.extension.Cotangent))
      have hfirst : ((eW.exteriorPower IA.d).symm.toLinearMap)
          ((u₀.toLinearEquiv.exteriorPower IA.d).toLinearMap z) = z := by
        have hu_eq : u₀.toLinearEquiv = eW := by
          dsimp only [u₀, eW]
          rw [Iso.toLinearEquiv_symm]
        have hu : u₀.toLinearEquiv.exteriorPower IA.d = eW.exteriorPower IA.d :=
          congrArg (fun e => e.exteriorPower IA.d) hu_eq
        change ((eW.exteriorPower IA.d).symm.toLinearMap)
          ((u₀.toLinearEquiv.exteriorPower IA.d).toLinearMap z) = z
        rw [hu]
        simpa only [LinearEquiv.coe_toLinearMap] using (eW.exteriorPower IA.d).symm_apply_apply z
      have hsec : (LinearMap.dualMap ((u₁.toLinearEquiv.exteriorPower (IA.d - 1)).symm.toLinearMap)) ψ zeroT =
          ψ zeroN := by
        change ψ (((u₁.toLinearEquiv.exteriorPower (IA.d - 1)).symm.toLinearMap) zeroT) = ψ zeroN
        congr 1
        have hs : ((u₁.toLinearEquiv.exteriorPower (IA.d - 1)).symm.toLinearMap) zeroT =
            (u₁.toLinearEquiv.symm.exteriorPower (IA.d - 1)).toLinearMap zeroT := by
          rw [LinearEquiv.exteriorPower_symm]
        rw [hs]
        dsimp only [u₁, zeroT, zeroN]
        change (u₁.toLinearEquiv.symm.exteriorPower (IA.d - 1))
          (ιMulti K (IA.d - 1) (fun _ => (0 : T.X (-1)))) = _
        have hmap := LinearEquiv.exteriorPower_apply_ιMulti (u₁.toLinearEquiv.symm)
          (IA.d - 1) (fun _ : Fin (IA.d - 1) => (0 : T.X (-1)))
        rw [hmap]
        congr 1
        funext _
        exact map_zero _
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, outT, out,
        TensorProduct.rid_tmul, LinearMap.applyₗ_apply_apply, LinearMap.id_apply,
        LinearMap.dualMap_apply]
      rw [hfirst]
      apply congrArg (fun c : K =>
        (TensorProduct.rid K (⋀[K]^IA.d UI.extension.CotangentSpace)).toLinearMap (z ⊗ₜ[K] c))
      exact hsec
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have cat_lemma : ∀ {X Y Z W : (Spec (CommRingCat.of K)).Modules}
      (β' : X ≅ Y) (det : Y ≅ Z) (u : Z ⟶ W) (v : Y ⟶ W),
      det.hom ≫ u = v → (β' ≪≫ det).hom ≫ u = β'.hom ≫ v := by
    intro X Y Z W β' det u v h
    rw [show (β' ≪≫ det).hom = β'.hom ≫ det.hom from Iso.trans_hom β' det,
      Category.assoc, h]
  have hI' := hI
  rw [hβ] at hI'
  refine hI'.trans ?_
  apply cat_lemma β _ _ _ ?_
  dsimp only [F]
  rw [Functor.mapIso_hom]
  refine (Functor.map_comp (tilde.functor (CommRingCat.of K)) _ _).symm.trans ?_
  congr 1
  apply ModuleCat.hom_ext
  exact hlin

end HodgeAtoms
