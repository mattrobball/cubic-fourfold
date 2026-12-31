module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- On the complex points of a smooth projective complex variety, rational singular
cohomology classes span the complex singular cohomology in every degree. -/
theorem smoothProjective_rationalToComplex_span_eq_top
    (V : SmoothProjectiveComplexVariety) (n : ℕ) :
    Submodule.span ℂ
      (Set.range (rationalToComplexCohomology (TopCat.of (ComplexPoint V.over)) n)) = ⊤ := by
  let hd := Smooth.exists_smoothOfRelativeDimension V.structureMap
  letI : SmoothOfRelativeDimension hd.choose V.structureMap := hd.choose_spec
  letI : IsManifold 𝓘(ℝ, Fin hd.choose → ℂ) ∞ (ComplexPoint V.over) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin hd.choose → ℂ) ∞ (ComplexPoint V.over))
  have hfinite : ∀ k : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint V.over))).homology k) :=
    fun k => finiteDimensional_singularHomology_of_compactManifold
      (𝓘(ℝ, Fin hd.choose → ℂ)) k (ComplexPoint V.over)
  let TD : TopCat.{0} := TopCat.of (ComplexPoint V.over)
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
  have hcomp := finiteComparison_rationalToComplexCoefficients (ComplexPoint V.over) hfinite n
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

/-- The rational-to-complex coefficient change on the total ordinary cohomology ring spans
the whole complex ring over `ℂ`. -/
theorem ordinaryCohomologyRing_change_span_eq_top (V : SmoothProjectiveComplexVariety) :
    Submodule.span ℂ
      (Set.range (fun z : OrdinaryCohomologyRing (ComplexPoint V.over) ℚ =>
        DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint V.over))) z)) =
      ⊤ := by
  classical
  let T := TopCat.of (ComplexPoint V.over)
  let change : OrdinaryCohomologyRing (ComplexPoint V.over) ℚ →
      OrdinaryCohomologyRing (ComplexPoint V.over) ℂ :=
    DirectSum.map (rationalToComplexCohomology T)
  let S := Submodule.span ℂ (Set.range change)
  have htop : S = ⊤ := by
    apply Submodule.eq_top_iff'.2
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | of r a =>
      have hspan := smoothProjective_rationalToComplex_span_eq_top V r
      have hmem : a ∈ Submodule.span ℂ
          (Set.range (rationalToComplexCohomology T r)) := by
        rw [hspan]
        trivial
      refine Submodule.span_induction (p := fun y _ =>
        DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r y ∈ S) ?_ ?_ ?_ ?_ hmem
      · intro y hy
        obtain ⟨u, rfl⟩ := hy
        refine Submodule.subset_span ⟨DirectSum.of _ r u, ?_⟩
        change DirectSum.map (rationalToComplexCohomology T)
          (DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d)) r u) =
          DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r
            (rationalToComplexCohomology T r u)
        rw [DirectSum.map_of]
      · have h0 : DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r
            (0 : ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) = 0 := by
          simpa only [DirectSum.lof_eq_of] using
            (DirectSum.lof (R := ℂ) ℕ (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r).map_zero
        rw [h0]
        exact Submodule.zero_mem _
      · intro y z hy hz hys hzs
        have hof : DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r (y + z) =
            DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r y +
            DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r z := by
          simpa only [DirectSum.lof_eq_of] using
            (DirectSum.lof (R := ℂ) ℕ (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r).map_add y z
        rw [hof]
        exact Submodule.add_mem _ hys hzs
      · intro c y hy hys
        have hof : DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r (c • y) =
            c • DirectSum.of (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r y := by
          simpa only [DirectSum.lof_eq_of] using
            (DirectSum.lof (R := ℂ) ℕ (fun d : ℕ => ↥(T.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) r).map_smul c y
        rw [hof]
        exact Submodule.smul_mem _ c hys
  exact htop

end HodgeAtoms
