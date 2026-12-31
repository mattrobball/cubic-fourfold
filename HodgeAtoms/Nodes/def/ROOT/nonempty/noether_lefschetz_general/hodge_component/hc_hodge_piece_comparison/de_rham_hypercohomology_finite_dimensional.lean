module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.degreewise_betti_finite_dimensional

/-!
# Finite-dimensionality of holomorphic de Rham hypercohomology

For a smooth projective integral scheme `X` over `Spec ℂ` and every natural number `n`,
HodgeConjecture's holomorphic de Rham hypercohomology `H_dR^n(X)` is finite-dimensional over `ℂ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth projective integral scheme `X` over `Spec ℂ` and every natural number `n`,
`H_dR^n(X)` is finite-dimensional over `ℂ`. -/
@[blueprint "de_rham_hypercohomology_finite_dimensional"]
theorem finiteDimensional_deRhamHypercohomology
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    FiniteDimensional ℂ (H_dR^(n : ℤ)(X)) := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let d : ℕ := TopologicalSpace.dim X.left
  let : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  have hfinite : ∀ m : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology m) := fun m =>
    HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
      (𝓘(ℝ, Fin d → ℂ)) m (ComplexPoint X)
  have hfinQ : FiniteDimensional ℚ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)) :=
    HodgeAtoms.finiteDimensional_smoothProjectiveRationalBetti.{0} X inferInstance n
  let : Module ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T) : Type) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨eBeta, -⟩ := (finiteComparison_rationalToComplexCoefficients (ComplexPoint X) hfinite n).1
  let eULiftC :
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
        (Opposite.op T) : Type) ≃ₗ[ℂ]
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T) : Type) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
  have hfinUL : FiniteDimensional ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T) : Type) :=
    LinearEquiv.finiteDimensional eBeta
  have hfinC : FiniteDimensional ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n).obj (Opposite.op T) : Type) :=
    LinearEquiv.finiteDimensional eULiftC.symm
  exact LinearEquiv.finiteDimensional (HodgeAtoms.singularToDeRhamComparison X n)

end HodgeAtoms
