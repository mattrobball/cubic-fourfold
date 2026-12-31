module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

public section

open CategoryTheory

namespace HodgeAtoms

/-- On a compact Hausdorff manifold charted by `Fin d → ℝ`, rational singular
cohomology classes, mapped to complex cohomology by change of coefficients,
span the whole complex group in every degree. -/
@[blueprint "rational_to_complex_span_compact_manifold"]
theorem compactManifold_rationalToComplex_span_eq_top
    (d : ℕ) (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace (Fin d → ℝ) T] (n : ℕ) :
    Submodule.span ℂ
      (Set.range (rationalToComplexCohomology (TopCat.of T) n)) = ⊤ := by
  haveI : ChartedSpace (EuclideanSpace ℝ (Fin d)) T :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.chartedSpaceComp T
  have hfinite : ∀ k : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of T)).homology k) :=
    fun k => finiteDimensional_singularHomology_of_compactTopologicalManifold (d := d) k T
  let TD : TopCat.{0} := TopCat.of T
  let HCP : ℕ → Type := fun k =>
    ↥(TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
  let HqP : ℕ → Type := fun k =>
    ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
  let data := rationalToComplexBettiCoefficients TD
  let HQ_U : ℕ → Type := fun k => (TauCeti.singularCohomologyFunctor
    (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op TD)
  let HC_U : ℕ → Type := fun k => (TauCeti.singularCohomologyFunctor
    (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op TD)
  let _ : ∀ k, Module ℚ (HC_U k) := fun k => Module.compHom (HC_U k) (algebraMap ℚ ℂ)
  let jmap : HQ_U n →ₗ[ℚ] HC_U n := (data.1.2.1 n).hom
  let eQ : HQ_U n ≃ₗ[ℚ] HqP n :=
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ TD).1 n).toLinearEquiv
  let eC : HC_U n ≃ₗ[ℂ] HCP n :=
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ TD).1 n).toLinearEquiv
  have hι : ∀ x : HqP n, rationalToComplexCohomology TD n x = eC (jmap (eQ.symm x)) := by
    intro x
    rw [rationalToComplexCohomology_apply TD n x, ← (rationalToComplexBettiCoefficients TD).2.2.1 n]
    rfl
  have hcomp := finiteComparison_rationalToComplexCoefficients T hfinite n
  obtain ⟨e, he⟩ := hcomp.1
  have hβ : ∀ t : TensorProduct ℚ ℂ (HQ_U n), e t = jmap.liftBaseChange ℂ t := by
    intro t
    simpa [jmap, data] using congrArg (fun f => f t) he
  have htm : ∀ t : TensorProduct ℚ ℂ (HQ_U n),
      eC (e t) ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology TD n)) := by
    intro t
    rw [hβ t]
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
    | tmul z x =>
      rw [LinearMap.liftBaseChange_tmul, map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨eQ x, ?_⟩
      rw [hι, LinearEquiv.symm_apply_apply]
  apply Submodule.eq_top_iff'.2
  intro y
  obtain ⟨t, ht⟩ := e.surjective (eC.symm y)
  have hy : y = eC (e t) := by rw [ht, LinearEquiv.apply_symm_apply]
  rw [hy]
  exact htm t

end HodgeAtoms
