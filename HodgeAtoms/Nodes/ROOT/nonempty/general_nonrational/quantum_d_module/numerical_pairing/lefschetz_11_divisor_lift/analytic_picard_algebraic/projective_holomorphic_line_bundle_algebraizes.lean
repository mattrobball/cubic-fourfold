module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.holomorphic_section_sheaf_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.evaluation_pullback_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.scheme_pullback_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.invertible_of_closed_stalk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes.analytic_invertible_closed_stalk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.invertible_analytic_coherent_algebraizes
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.scheme_lft_projective
import HodgeAtoms.Nodes.holomorphic_section_sheaf_iso_fiberwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Under the hypotheses below, every holomorphic line bundle on `Y(ℂ)` is holomorphically
isomorphic to the analytification of an algebraic invertible sheaf on `Y`; the induced map
of total spaces is holomorphic. -/
@[blueprint "projective_holomorphic_line_bundle_algebraizes"]
theorem exists_algebraic_line_bundle_analytic_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (hY : «def.projective_variety» Y.left Y.hom)
    (ι : Type) (Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ ι)
    [Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω] :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
      ∃ e : ∀ x : ComplexPoint Y, Z.Fiber x ≃L[ℂ] (generalAnalyticLineBundle Y L).Fiber x,
        ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
          (fun p : Bundle.TotalSpace ℂ Z.Fiber =>
            Bundle.TotalSpace.mk' ℂ p.1 (e p.1 p.2)) := by
  haveI : IsProjective Y.hom := hY.2
  haveI hLFT : LocallyOfFiniteType Y.hom := inferInstance
  let S := holomorphicSectionSheaf d (ComplexPoint Y) ℂ ι Z
  obtain ⟨N, hNinv, hN⟩ := @evaluationPullbackTransport Y d _ S
    (holomorphicSectionSheaf_isInvertible d (ComplexPoint Y) ι Z)
  haveI := hNinv
  obtain ⟨M, hMinv, hM⟩ := schemePullbackTransport Y d hLFT N
  haveI := hMinv
  obtain ⟨F, hFcoh, ⟨eF⟩⟩ := exists_isCoherent_analytificationModules_iso_of_isInvertible
    (schemeLFTOfOverComplex Y hLFT) (scheme_lft_projective Y hLFT) M
  haveI : SheafOfModules.IsCoherent F := hFcoh
  haveI : TauCeti.SheafOfModules.IsInvertible
      ((ComplexAnalytic.analytificationModules (schemeLFTOfOverComplex Y hLFT)).obj F) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso eF.symm
  haveI : JacobsonSpace Y.left := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace Y.hom
  have hFinv : TauCeti.SheafOfModules.IsInvertible F :=
    @invertible_of_closed_stalk_generator Y.left _ F
      (SheafOfModules.IsCoherent.isFinitePresentation F)
      (fun x hx => @analytic_invertible_closed_stalk_generator Y d _ _ _ _ _ hY F
        (TauCeti.SheafOfModules.IsInvertible.of_iso eF.symm) x hx)
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left := ⟨F, hFinv⟩
  haveI : TauCeti.SheafOfModules.IsInvertible L.obj := hFinv
  obtain ⟨hFN⟩ := hM F eF
  obtain ⟨hAna⟩ := hN F hFN
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  haveI : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map a)
      (coverPreserving_opens_map a)
  let φ := pointwiseEvaluationRingSheafMorphism Y d a rfl
  have ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z) := by
    intro z
    rw [Point.map_id]
    rfl
  have hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U)) (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ =
          Point.evaluate U s (Point.map (𝟙 Y) z) := by
    intro U s z hz
    have hφeq : φ = (sheafCompose _ (forget₂ CommRingCat RingCat)).map
        (pointwiseEvaluationSheafMorphism Y d) :=
      pointwiseEvaluationRingSheafMorphism_eq_map Y d
    rw [hφeq, Point.map_id]
    exact pointwiseEvaluationSheafMorphism_apply Y d U s z hz
  have hInv := invertiblePullbackHolomorphicLineBundle Y d hY L a ha φ hφ
  obtain ⟨hT2, hE, hU⟩ := hInv.2
  obtain ⟨eSec, -⟩ := hU.exists
  haveI := hE
  have hAnaEq := analytificationOfModule_eq_pullback_pointwiseEvaluation Y d F a rfl
  rw [hAnaEq] at hAna
  let Φ : holomorphicSectionSheaf d (ComplexPoint Y) ℂ
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I
        (generalAnalyticLineBundle Y L) ≅
      holomorphicSectionSheaf d (ComplexPoint Y) ℂ ι Z := eSec.symm ≪≫ hAna
  obtain ⟨g, hg, -, -⟩ := holomorphicSectionSheaf_iso_fiberwise d (ComplexPoint Y) ℂ ℂ
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I ι
    (generalAnalyticLineBundle Y L) Z Φ
  haveI : ∀ x : ComplexPoint Y, T2Space (Z.Fiber x) :=
    fun _ => inferInstanceAs (T2Space ℂ)
  haveI : ∀ x : ComplexPoint Y, T2Space ((generalAnalyticLineBundle Y L).Fiber x) :=
    fun _ => inferInstanceAs (T2Space ℂ)
  haveI : ∀ x : ComplexPoint Y, FiniteDimensional ℂ (Z.Fiber x) :=
    fun _ => inferInstanceAs (FiniteDimensional ℂ ℂ)
  haveI : ∀ x : ComplexPoint Y, FiniteDimensional ℂ ((generalAnalyticLineBundle Y L).Fiber x) :=
    fun _ => inferInstanceAs (FiniteDimensional ℂ ℂ)
  refine ⟨L, fun x => LinearEquiv.toContinuousLinearEquiv (g x), ?_⟩
  exact hg

end HodgeAtoms
