module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_double_self_contraction_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_local_det_tilde_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.wedge_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_extension_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On an affine presentation of a smooth chart, the chart's differential
identification is the determinant comparison of the quasi-isomorphism to the
cotangent complex of the identity presentation. -/
@[blueprint "HodgeAtoms.smooth_sigma_affine_formula"]
theorem smooth_sigma_affine_formula {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] [Nontrivial K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (hUsmooth : Algebra.Smooth R K) :
    let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
    let UI := smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth
    let φI : U.extension.Hom UI.extension := extension_to_self U.extension
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange K)
    let dQ := ModuleCat.ofHom UI.extension.cotangentComplex
    let P := HomologicalComplex.double dP hRel
    let T := HomologicalComplex.double dQ hRel
    letI : SmoothOfRelativeDimension A.d A.p := A.smooth
    letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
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
    let G := Scheme.Modules.pullback U.source
    let F := tilde.functor (CommRingCat.of K)
    let chartA := affineChartCotangentFactors A.p base U.extension U.ambient U.source
      U.overBase U.cartesian
    let chartI := affineChartCotangentFactors IA.p base UI.extension UI.ambient UI.source
      UI.overBase UI.cartesian
    let eN := chartA.2.choose_spec.exists.choose
    let eE := chartA.1.exists.choose
    let eQ := G.mapIso (asIso ((Scheme.Modules.pullbackId A.W).inv.app
      (schemeDifferentialPair (A.e ≫ f)).1)) ≪≫ chartI.1.exists.choose
    let eMlin : U.extension.Cotangent ≃ₗ[K] P.X (-1) :=
      (TensorProduct.lid K U.extension.Cotangent).symm ≪≫ₗ
        (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm
    let eVlin : U.extension.CotangentSpace ≃ₗ[K] P.X 0 :=
      (TensorProduct.lid K U.extension.CotangentSpace).symm ≪≫ₗ
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm
    let eW : UI.extension.CotangentSpace ≃ₗ[K] T.X 0 :=
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).toLinearEquiv.symm
    ∀ (hP : HasTwoTermProjectiveRanks P A.d (A.d - 1)) (hT : HasTwoTermProjectiveRanks T 1 0)
      [Module.FinitePresentation K ((P.X (-1)).exteriorPower (A.d - 1))]
      [((Scheme.Modules.pullback A.i).obj
        ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
              S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom))).IsQuasicoherent]
      [(A.i.conormal.obj).IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf A.d).obj
      ((Scheme.Modules.pullback A.i).obj
        ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
              S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom)))).IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
        A.i.conormal.obj).IsFinitePresentation]
      (g : P ⟶ T) [QuasiIso g]
      (hs₀ : Function.Surjective (g.f 0).hom) (hs₁ : Function.Surjective (g.f (-1)).hom),
      g.f 0 ≫ (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫
          ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φI).liftBaseChange K) →
      let zeroGen := ιMulti K 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid K (⋀[K]^1 UI.extension.CotangentSpace)).toLinearMap.comp
        (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap)
          (LinearMap.applyₗ (R := K) (M₂ := K) zeroGen))
      let k := out.comp (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁).toLinearMap
      let lam := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
        U.source (P.X 0) (P.X (-1)) (eE ≪≫ F.mapIso eVlin.toModuleIso)
        (eN ≪≫ F.mapIso eMlin.toModuleIso)
      G.map (Classical.choose (smoothChart_wedge_data f A hA)).hom ≫
          (eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁
            (ModuleCat.of K UI.extension.CotangentSpace))).symm).hom =
        lam.hom ≫ F.map (ModuleCat.ofHom k) := by
  intro IA UI φI hRel dP dQ P T G F chartA chartI eN eE eQ eMlin eVlin eW hP hT _ _ _ _ _ g _
    hs₀ hs₁ hg zeroGen out k lam
  letI : SmoothOfRelativeDimension A.d A.p := A.smooth
  letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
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
  have hσ := Classical.choose_spec (smoothChart_wedge_data f A hA)
  obtain ⟨aA, bA, hAseq, wA, hAexact, haA, haffA, hbA, hwA, hσAeq⟩ := hσ
  have hmaps := smoothChart_affine_maps_compatibility A
    (smoothChart_structural_smooth f A hA) U hUsmooth aA bA haA hbA
  have hRankA := chart_cotangent_ranks base A.p A.d (A.d - 1) A.i
    (hasConstantRank_of_free_cover A.i.conormal.obj (A.d - 1) A.conormalRank)
    U.source U.extension U.ambient U.overBase U.cartesian
  have hRankI := chart_cotangent_ranks base IA.p IA.d (IA.d - 1) IA.i
    (hasConstantRank_of_free_cover IA.i.conormal.obj (IA.d - 1) IA.conormalRank)
    UI.source UI.extension UI.ambient UI.overBase UI.cartesian
  letI : Module.Finite K U.extension.Cotangent := hRankA.2.1
  letI : Module.Projective K U.extension.Cotangent := hRankA.2.2.1
  letI : Module.Finite K UI.extension.CotangentSpace := hRankI.1.1
  letI : Module.Projective K UI.extension.CotangentSpace := hRankI.1.2.1
  letI : Subsingleton UI.extension.Cotangent := self_cotangent_subsingleton
  have hshort := smooth_extension_short_exact U.extension UI.extension φI
  have hIsurj := extension_to_self_termwise_surjective U.extension
  have hS := affine_double_self_contraction_degree (A := K) U.source A.i.conormal.obj
    ((Scheme.Modules.pullback A.i).obj (schemeDifferentialPair A.p).1)
    (schemeDifferentialPair (A.e ≫ f)).1
    (ModuleCat.of K U.extension.Cotangent) (ModuleCat.of K U.extension.CotangentSpace)
    (ModuleCat.of K UI.extension.Cotangent) (ModuleCat.of K UI.extension.CotangentSpace)
    A.d (A.d - 1) (Nat.sub_add_cancel A.positive).symm aA bA wA hwA
    hRankA.2.2.2 hRankI.1.2.2
    U.extension.cotangentComplex (ModuleCat.ofHom UI.extension.cotangentComplex)
    (Algebra.Extension.CotangentSpace.map φI) hshort.1 hshort.2 hIsurj.2 eN eE eQ
    hmaps.1 hmaps.2 hP hT g hs₀ hs₁ hg
  have hF := affine_local_det_tilde_factor A.p A.i A.d A.regular A.positive A.conormalRank
    U.source (P.X 0) (P.X (-1)) (eE ≪≫ F.mapIso eVlin.toModuleIso)
    (eN ≪≫ F.mapIso eMlin.toModuleIso)
  dsimp only [lam]
  rw [hσAeq, hF]
  refine (congrArg (· ≫ _) (G.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) hS

end HodgeAtoms
