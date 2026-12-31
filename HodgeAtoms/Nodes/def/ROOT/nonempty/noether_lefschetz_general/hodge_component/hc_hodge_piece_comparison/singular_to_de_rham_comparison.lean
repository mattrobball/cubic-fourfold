module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective

/-!
# Canonical singular-to-holomorphic de Rham comparison isomorphism

For a smooth projective integral scheme `X` over `Spec ℂ` and every natural number `n`, this file
defines the canonical `ℂ`-linear isomorphism from Tau Ceti singular cohomology `H^n(X(ℂ); ℂ)` to
HodgeConjecture's holomorphic de Rham hypercohomology `H_dR^n(X)` by passing through rational
singular cohomology, rational constant-sheaf cohomology, and scalar extension to `ℂ`.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- The canonical `ℂ`-linear comparison isomorphism `H^n(X(ℂ); ℂ) ≃ₗ[ℂ] H_dR^n(X)` for a smooth
projective integral scheme `X` over `Spec ℂ`, constructed by comparing Tau Ceti complex singular
cohomology with `ℂ ⊗[ℚ] H^n(X(ℂ); ℚ)` and extending scalars on the rational constant-sheaf to
holomorphic de Rham map. -/
@[blueprint "singular_to_de_rham_comparison"]
noncomputable def singularToDeRhamComparison
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
      (Opposite.op (TopCat.of (ComplexPoint X))) ≃ₗ[ℂ] H_dR^(n : ℤ)(X) :=
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let d : ℕ := TopologicalSpace.dim X.left
  letI : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  let hfinite : ∀ m : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology m) := fun m =>
    finiteDimensional_singularHomology_of_compactManifold (𝓘(ℝ, Fin d → ℂ)) m (ComplexPoint X)
  let HC :=
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) n).obj (Opposite.op T) : Type)
  let HC_ULift :=
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T) : Type)
  letI : Module ℚ HC_ULift := Module.compHom HC_ULift (algebraMap ℚ ℂ)
  let eULiftC : HC ≃ₗ[ℂ] HC_ULift :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
  let eBeta :
      (ℂ ⊗[ℚ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T) : Type)) ≃ₗ[ℂ] HC_ULift :=
    LinearEquiv.ofBijective
      (((rationalToComplexBettiCoefficients T).1.2.1 n).hom.liftBaseChange ℂ)
      (by
        obtain ⟨e, he⟩ := (finiteComparison_rationalToComplexCoefficients (ComplexPoint X) hfinite n).1
        have hcoe : (⇑(((rationalToComplexBettiCoefficients T).1.2.1 n).hom.liftBaseChange ℂ)) = ⇑e := by
          funext t
          exact (LinearMap.congr_fun he t).symm
        rw [hcoe]
        exact e.bijective)
  let eULiftQ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℚ T).1).toLinearEquiv
  let eHC :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℚ T)).toLinearEquiv
  let eSheaf := (rationalCohomologyLinearEquivSingularCohomology X n).symm
  let eTensor := (eULiftQ.trans (eHC.trans eSheaf)).baseChange ℚ ℂ _ _
  let eDeRham :=
    LinearEquiv.ofBijective
      ((fieldToDeRhamCohomologyLinear ℚ X n).liftBaseChange ℂ)
      (private_decl% (HodgeAtoms.TwistInvariance.betti_deRham_complexification_bijective X n))
  eULiftC.trans (eBeta.symm.trans (eTensor.trans eDeRham))


/-- The canonical comparison is the composite of the complex ULift identification, the inverse
coefficient extension, the base change of the rational cochain and constant-sheaf comparisons,
and the base change of the rational de Rham comparison. -/
@[blueprint "HodgeAtoms.singularToDeRhamComparison_eq"]
theorem singularToDeRhamComparison_eq
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    singularToDeRhamComparison X n =
      let T : TopCat.{0} := TopCat.of (ComplexPoint X)
      let d : ℕ := TopologicalSpace.dim X.left
      letI : SmoothOfRelativeDimension d X.hom :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
        IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
      letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
      let hfinite : ∀ m : ℕ,
          FiniteDimensional ℚ
            ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
              (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology m) := fun m =>
        finiteDimensional_singularHomology_of_compactManifold (𝓘(ℝ, Fin d → ℂ)) m (ComplexPoint X)
      let HC :=
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n).obj (Opposite.op T) : Type)
      let HC_ULift :=
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T) : Type)
      letI : Module ℚ HC_ULift := Module.compHom HC_ULift (algebraMap ℚ ℂ)
      let eULiftC : HC ≃ₗ[ℂ] HC_ULift :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
      let eBeta :
          (ℂ ⊗[ℚ]
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T) : Type)) ≃ₗ[ℂ] HC_ULift :=
        LinearEquiv.ofBijective
          (((rationalToComplexBettiCoefficients T).1.2.1 n).hom.liftBaseChange ℂ)
          (by
            obtain ⟨e, he⟩ := (finiteComparison_rationalToComplexCoefficients (ComplexPoint X) hfinite n).1
            have hcoe : (⇑(((rationalToComplexBettiCoefficients T).1.2.1 n).hom.liftBaseChange ℂ)) = ⇑e := by
              funext t
              exact (LinearMap.congr_fun he t).symm
            rw [hcoe]
            exact e.bijective)
      let eULiftQ :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).toLinearEquiv
      let eHC :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℚ T)).toLinearEquiv
      let eSheaf := (rationalCohomologyLinearEquivSingularCohomology X n).symm
      let eTensor := (eULiftQ.trans (eHC.trans eSheaf)).baseChange ℚ ℂ _ _
      let eDeRham :=
        LinearEquiv.ofBijective
          ((fieldToDeRhamCohomologyLinear ℚ X n).liftBaseChange ℂ)
          ((HodgeAtoms.TwistInvariance.betti_deRham_complexification_bijective X n))
      eULiftC.trans (eBeta.symm.trans (eTensor.trans eDeRham)) := by
  rfl

end HodgeAtoms
