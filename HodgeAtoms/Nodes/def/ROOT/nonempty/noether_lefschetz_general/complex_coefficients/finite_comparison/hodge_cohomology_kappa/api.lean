module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.hodge_cohomology_kappa
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.hodge_cohomology_kappa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The kappa equivalence sends a pure tensor `z ⊗ a` to `z` times the rational-to-complex
cohomology of the rational cochain-model comparison of `a`. -/
theorem hodgeRationalTensorComplexEquiv_tmul (T : TopCat.{0}) (m : ℕ)
    (hfin : ∀ k : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology k))
    (z : ℂ) (a : AlgebraicTopology.Singular.Cohomology ℚ T m) :
    hodgeRationalTensorComplexEquiv T m hfin (z ⊗ₜ[ℚ] a) =
      z • rationalToComplexCohomology T m ((cochainModelComparison ℚ T m).hom a) := by
  -- The finite-comparison equivalence on a pure tensor.
  have hbeta : ∀ (w : ℂ)
      (x : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op T))),
      ((finiteComparison_rationalToComplexCoefficients ↥T hfin m).1.choose) (w ⊗ₜ[ℚ] x) =
        w • ((rationalToComplexBettiCoefficients T).1.2.1 m).hom x := by
    intro w x
    have hspec := (finiteComparison_rationalToComplexCoefficients ↥T hfin m).1.choose_spec
    have h1 := LinearMap.congr_fun hspec (w ⊗ₜ[ℚ] x)
    rw [show ((finiteComparison_rationalToComplexCoefficients ↥T hfin m).1.choose)
          (w ⊗ₜ[ℚ] x) =
        ((finiteComparison_rationalToComplexCoefficients ↥T hfin m).1.choose).toLinearMap
          (w ⊗ₜ[ℚ] x) from rfl, h1]
    exact LinearMap.liftBaseChange_tmul ℂ
      ((rationalToComplexBettiCoefficients T).1.2.1 m).hom w x
  -- ULift roundtrips are definitional: the symm of the rational ULift comparison is its
  -- inverse morphism as a function, and likewise for the complex comparison; the `rfl`
  -- closing `hRHS` below is exactly these two roundtrips.
  -- Expand the right-hand side by the ULift description of coefficient change.
  have hRHS : rationalToComplexCohomology T m ((cochainModelComparison ℚ T m).hom a) =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
          (singularCochainULiftIso ℂ T).1).toLinearEquiv)
        (((rationalToComplexBettiCoefficients T).1.2.1 m).hom
          ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
            (singularCochainULiftIso ℚ T).1).toLinearEquiv).symm
            ((cochainModelComparison ℚ T m).hom a))) := by
    rw [rationalToComplexCohomology_apply, ← (rationalToComplexBettiCoefficients T).2.2.1 m]
    simp only [ModuleCat.comp_apply, Functor.mapIso_inv, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    rfl
  -- Expand kappa by its definition as a calc, using congrArg (defeq) rather than
  -- rewriting the choose term syntactically.
  set eQ := (cochainModelComparison ℚ T m).toLinearEquiv with heQdef
  set unliftQ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
    (singularCochainULiftIso ℚ T).1).toLinearEquiv with hunliftQdef
  set unliftC := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
    (singularCochainULiftIso ℂ T).1).toLinearEquiv with hunliftCdef
  set betaE := (finiteComparison_rationalToComplexCoefficients ↥T hfin m).1.choose with hbetaEdef
  calc hodgeRationalTensorComplexEquiv T m hfin (z ⊗ₜ[ℚ] a)
      = unliftC (betaE (z ⊗ₜ[ℚ] unliftQ.symm (eQ a))) := rfl
    _ = unliftC (z • ((rationalToComplexBettiCoefficients T).1.2.1 m).hom
          (unliftQ.symm (eQ a))) := congrArg unliftC (hbeta z _)
    _ = z • unliftC (((rationalToComplexBettiCoefficients T).1.2.1 m).hom
          (unliftQ.symm (eQ a))) := map_smul _ _ _
    _ = z • rationalToComplexCohomology T m ((cochainModelComparison ℚ T m).hom a) :=
        congrArg (z • ·) hRHS.symm

end HodgeAtoms
