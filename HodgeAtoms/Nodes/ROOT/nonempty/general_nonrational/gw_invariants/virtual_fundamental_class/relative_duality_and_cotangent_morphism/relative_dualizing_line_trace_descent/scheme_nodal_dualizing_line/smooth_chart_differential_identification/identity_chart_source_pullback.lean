module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_sigma_formula_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.chart_source_coordinate

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- The identity-chart contraction after étale extension of its affine
source, in the coordinates of the two terms of the extended complex. -/
theorem identity_chart_source_pullback {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] (A : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] [Nontrivial K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (hUsmooth : Algebra.Smooth R K) {L : Type u} [CommRing L] [Algebra K L] [Algebra.Etale K L] :
    let IA := smooth_identity_chart A (smoothChart_structural_smooth f A hA)
    let UI := smooth_identity_presentation A (smoothChart_structural_smooth f A hA) U hUsmooth
    letI : SmoothOfRelativeDimension IA.d IA.p := IA.smooth
    letI : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
    letI : Algebra.Smooth R UI.extension.Ring := UI.smooth
    letI : IsOpenImmersion UI.source := UI.sourceOpen
    letI : IsOpenImmersion UI.ambient := UI.ambientOpen
    letI : IsClosedImmersion IA.i := IA.regular.1
    letI : Algebra.Smooth R K := hUsmooth
    let G := Scheme.Modules.pullback UI.source
    let chartI := affineChartCotangentFactors IA.p base UI.extension UI.ambient UI.source
      UI.overBase UI.cartesian
    let eE := chartI.1.exists.choose
    let eN := chartI.2.choose_spec.exists.choose
    let eQ := G.mapIso ((Scheme.Modules.pullbackId A.W).symm.app
      (schemeDifferentialPair (A.e ≫ f)).1) ≪≫ eE
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange L)
    let P := HomologicalComplex.double dP hRel
    ∀ (hP : HasTwoTermProjectiveRanks P IA.d (IA.d - 1))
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
      letI := hP.finite₁
      letI := hP.projective₁
      letI : Module.FinitePresentation L ((P.X (-1)).exteriorPower (IA.d - 1)) :=
        Module.finitePresentation_of_projective L (⋀[L]^(IA.d - 1) (P.X (-1)))
      let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
      letI : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      let F := tilde.functor (CommRingCat.of L)
      let term {Z : IA.W.Modules} {W : ModuleCat.{u} K}
          (e : G.obj Z ≅ (tilde.functor (CommRingCat.of K)).obj W) :=
        ((Scheme.Modules.pullbackComp ρ UI.source).app Z).symm ≪≫
        (Scheme.Modules.pullback ρ).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app W ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) W)
      let X := ModuleCat.of L (L ⊗[K] M)
      let wP : X ≅ P.X 0 := (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
      let wN : ModuleCat.of L (L ⊗[K] N) ≅ P.X (-1) := (HomologicalComplex.doubleXIso₀ dP hRel).symm
      let α := affineLocalDeterminantTildeIso IA.p IA.i IA.d IA.regular IA.positive IA.conormalRank
        (ρ ≫ UI.source) (P.X 0) (P.X (-1)) (term eE ≪≫ F.mapIso wP) (term eN ≪≫ F.mapIso wN)
      let out := (wP.toLinearEquiv.exteriorPower 1).symm.toLinearMap.comp
        (zeroExteriorEval (P.X 0) (P.X (-1)))
      (Scheme.Modules.pullback (ρ ≫ UI.source)).map
          (Classical.choose (smoothChart_wedge_data f IA hA)).hom ≫ (term eQ).hom =
        α.hom ≫ F.map (ModuleCat.ofHom out) ≫ F.map (ModuleCat.exteriorPower.iso₁ X).hom := by
  intro IA UI G chartI eE eN eQ hRel dP P hP hEP₀ hEP₁ hExtP hFPP M N ρ F term X wP wN α out
  have : SmoothOfRelativeDimension IA.d IA.p := IA.smooth
  have : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
  have : Algebra.Smooth R UI.extension.Ring := UI.smooth
  have : Algebra.Smooth R K := hUsmooth
  have : IsOpenImmersion UI.source := UI.sourceOpen
  have : IsOpenImmersion UI.ambient := UI.ambientOpen
  have : IsClosedImmersion IA.i := IA.regular.1
  have : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let s := (Classical.choose (smoothChart_wedge_data f IA hA)).hom
  have : Module.Finite L (P.X (-1)) := hP.finite₁
  have : Module.Projective L (P.X (-1)) := hP.projective₁
  have hP₁ : Module.FinitePresentation L (⋀[L]^0 (P.X (-1))) :=
    Module.finitePresentation_of_projective L (⋀[L]^0 (P.X (-1)))
  have : Module.FinitePresentation L ((P.X (-1)).exteriorPower 0) := hP₁
  have : Subsingleton N := self_cotangent_subsingleton (R := R) (B := K)
  have hN : Module.FinitePresentation K (N.exteriorPower 0) :=
    Module.finitePresentation_of_projective K (⋀[K]^0 N)
  have : Module.FinitePresentation K ((ModuleCat.of K UI.extension.Cotangent).exteriorPower (IA.d - 1)) := hN
  have : Module.FinitePresentation L ((ModuleCat.of L (L ⊗[K] N)).exteriorPower 0) :=
    Module.FinitePresentation.of_equiv (wN.toLinearEquiv.exteriorPower 0).symm
  have : ((SheafOfModules.exteriorPower IA.W.sheaf 0).obj IA.i.conormal.obj).IsFinitePresentation := hFPP
  have : ((SheafOfModules.exteriorPower IA.W.sheaf 1).obj
      ((Scheme.Modules.pullback IA.i).obj (schemeDifferentialPair IA.p).1)).IsQuasicoherent := hExtP
  have hzero : (TensorProduct.rid K (⋀[K]^1 M)).toLinearMap.comp
      (TensorProduct.map LinearMap.id
        (LinearMap.applyₗ (R := K) (M₂ := K) (exteriorPower.ιMulti K 0 (fun _ => (0 : N))))) =
      zeroExteriorEval M N := by
    apply TensorProduct.ext'
    intro x ψ
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.applyₗ_apply_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, zeroExteriorEval_tmul]
  have hunit := identity_chart_sigma_formula_unit f A hA U hUsmooth
  let D₀ := ModuleCat.of K ((⋀[K]^1 M) ⊗[K] Module.Dual K (⋀[K]^0 N))
  let V₀ := ModuleCat.of K (⋀[K]^1 M)
  have hunit' := hunit.trans (congrArg (fun k => _ ≫
    (tilde.functor (CommRingCat.of K)).map (ModuleCat.ofHom k : D₀ ⟶ V₀)) hzero)
  exact chart_source_coordinate IA.p IA.i IA.regular IA.positive IA.conormalRank
    M N (P.X 0) (P.X (-1)) eE eN wP wN s eQ hunit'

end HodgeAtoms
