module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.lefschetz_compatibility
import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.RingTheory.TensorProduct.IsDomain

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Rational structure of degree-two cohomology of the complex points: the change of coefficients
`ℚ → ℂ` is injective, its image spans, rational degree-two cohomology is finite-dimensional, and the
mixed Kronecker pairing and the Lefschetz form commute with the change of coefficients, using
the same rational homology class for both coefficient fields. The Lefschetz comparison applies
when `2 ≤ N`, with the rational fundamental class as the homology input. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure"]
theorem liebermanRationalStructure
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let ι := rationalToComplexCohomology T 2
    Function.Injective ι ∧ Submodule.span ℂ (Set.range ι) = ⊤ ∧
      FiniteDimensional ℚ (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) ∧
      (∀ x (c : Singular.Homology ℚ T 2),
        mixedKroneckerPairing ℂ T 2 (ι x) c = (mixedKroneckerPairing ℚ T 2 x c : ℂ)) ∧
      (∀ (hN : 2 ≤ N) (w x y : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
        liebermanLefschetzForm ℂ T N hN (ι w) (rationalFundamentalClass N X) (ι x) (ι y) =
          (liebermanLefschetzForm ℚ T N hN w (rationalFundamentalClass N X) x y : ℂ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let data := rationalToComplexBettiCoefficients T
    let HQ := fun n => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let HC := fun n => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    let j : HQ 2 →ₗ[ℚ] HC 2 := (data.1.2.1 2).hom
    let eQ : HQ 2 ≃ₗ[ℚ] T.singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).toLinearEquiv
    let eC : HC 2 ≃ₗ[ℂ] T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).toLinearEquiv
    have hι : ∀ x, rationalToComplexCohomology T 2 x = eC (j (eQ.symm x)) := by
      intro x
      rfl
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
    have hfinite := finiteDimensional_singularHomology_smoothProjectiveComplexPoint X
    have hcomparison := finiteComparison_rationalToComplexCoefficients
      (ComplexPoint X) hfinite 2
    have hj : Function.Injective j := by
      simpa [j, data] using hcomparison.2.1
    intro x y hxy
    apply eQ.symm.injective
    apply hj
    apply eC.injective
    rw [← hι x, ← hι y, hxy]
  ·
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let data := rationalToComplexBettiCoefficients T
    let HQ := fun n => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let HC := fun n => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    let H := HQ 2
    letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    let j : HQ 2 →ₗ[ℚ] HC 2 := (data.1.2.1 2).hom
    let eQ : HQ 2 ≃ₗ[ℚ] T.singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).toLinearEquiv
    let eC : HC 2 ≃ₗ[ℂ] T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).toLinearEquiv
    have hι : ∀ x, rationalToComplexCohomology T 2 x = eC (j (eQ.symm x)) := by
      intro x
      rfl
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
    have hfinite := finiteDimensional_singularHomology_smoothProjectiveComplexPoint X
    have hcomparison := finiteComparison_rationalToComplexCoefficients
      (ComplexPoint X) hfinite 2
    obtain ⟨e, he⟩ := hcomparison.1
    have hβ : ∀ t, e t = j.liftBaseChange ℂ t := by
      intro t
      simpa [j, data] using congrArg (fun f => f t) he
    have hspan : ∀ t : TensorProduct ℚ ℂ H,
        eC (e t) ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology T 2)) := by
      intro t
      rw [hβ t]
      induction t using TensorProduct.inductionOn with
      | add a b ha hb =>
          simp only [map_add]
          exact Submodule.add_mem _ ha hb
      | tmul z x =>
          rw [LinearMap.liftBaseChange_tmul, map_smul]
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨eQ x, ?_⟩
          rw [hι]
          simp
    apply Submodule.eq_top_iff'.2
    intro y
    obtain ⟨t, ht⟩ := e.surjective (eC.symm y)
    have hy : y = eC (e t) := by rw [ht]; simp
    rw [hy]
    exact hspan t
  ·
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    have hHom := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ X 2
    exact (T.finite_singularCohomology_iff 2).mpr hHom
  ·
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    intro x c
    exact liebermanRationalStructurePairingCompatibility T 2 x c
  ·
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    intro hN w x y
    exact liebermanRationalStructureLefschetzCompatibility T N hN w x y
      (rationalFundamentalClass N X)

end HodgeAtoms
