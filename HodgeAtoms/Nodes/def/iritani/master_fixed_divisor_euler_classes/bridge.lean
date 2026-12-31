module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_gysin_iso
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.orientation_data
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- **Self-intersection of a finite Borel Gysin pushforward of `1` along an invariant divisor.**
Let `iota : D ⟶ W` be a closed immersion of complex schemes, identified by an equivariant
isomorphism `α : W ≅ W'` with `j : D ⟶ W'`, and let `L` be an equivariant line bundle on the
complex points of `W'` with an invariant section `σ` vanishing exactly on `j`, with holomorphic
coordinates of nonzero derivative at each zero. For complex chart dimensions `d` and `d + 1` of
`D` and `W` and finite Borel stage manifold structures at every stage, if the stage-two map of
`iota` is a smooth embedding for the chart structures chosen in those stage structures, then the
Borel pullback along `iota` of the finite Borel complex Gysin pushforward of `1` along `iota` is the
pure degree-two class given by restricting the equivariant first Chern class of `L` along `j`. -/
theorem finiteBorelComplexGysin_one_pullback_eq_chern_of_iso {D W W' : Over S}
    [MulAction ℂˣ (ComplexPoint D)] [ContinuousSMul ℂˣ (ComplexPoint D)]
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    [MulAction ℂˣ (ComplexPoint W')] [ContinuousSMul ℂˣ (ComplexPoint W')]
    (iota : D ⟶ W)
    (hiota : ∀ (t : ℂˣ) (y : ComplexPoint D),
      Point.continuousMap iota (t • y) = t • Point.continuousMap iota y)
    (α : W ≅ W')
    (hα : ∀ (t : ℂˣ) (y : ComplexPoint W),
      Point.continuousMap α.hom (t • y) = t • Point.continuousMap α.hom y)
    (j : D ⟶ W')
    (hj : ∀ (t : ℂˣ) (y : ComplexPoint D),
      Point.continuousMap j (t • y) = t • Point.continuousMap j y)
    (hjα : iota ≫ α.hom = j)
    (L : ComplexPoint W' → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : ComplexPoint W'), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : ComplexPoint W') (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : ComplexPoint W') (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    {d : ℕ} [SmoothOfRelativeDimension d D.hom] [SmoothOfRelativeDimension (d + 1) W.hom]
    [SmoothOfRelativeDimension (d + 1) W'.hom]
    (hD : BorelStageComplexManifolds (ComplexPoint D) d)
    (hW : BorelStageComplexManifolds (ComplexPoint W) (d + 1))
    (σ : ∀ y, L y) (hinv : ∀ (t : ℂˣ) (y : ComplexPoint W'), ρ t y (σ y) = σ (t • y))
    (hzero : ∀ y, σ y = 0 ↔ y ∈ Set.range (Point.map j))
    (hcoord : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω
        (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2)
        (trivializationAt ℂ L y₀).baseSet ∧
      ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
        mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ)
          (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (hemb :
      letI := (hD 2).choose
      letI := (hD 2).choose_spec.choose
      letI := (hD 2).choose_spec.choose_spec.choose
      letI := (hW 2).choose
      letI := (hW 2).choose_spec.choose
      letI := (hW 2).choose_spec.choose_spec.choose
      IsSmoothEmbedding 𝓘(ℂ, Fin (d + 2) → ℂ) 𝓘(ℂ, Fin (d + 1 + 2) → ℂ) ω
        (borelApproximationMap (Point.continuousMap iota) hiota 2)) :
    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iota) hiota
        (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d)
          (Point.continuousMap iota) hiota hD hW 1) =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom
          (equivariantFirstChernClass (ComplexPoint W') L ρ h₁ hₘ hc)) := by
  -- Stage-two chart instances chosen in the stage structures `hD` and `hW`.
  letI := (hD 2).choose
  letI := (hD 2).choose_spec.choose
  letI := (hD 2).choose_spec.choose_spec.choose
  letI := (hD 2).choose_spec.choose_spec.choose_spec.1
  letI := (hW 2).choose
  letI := (hW 2).choose_spec.choose
  letI := (hW 2).choose_spec.choose_spec.choose
  letI := (hW 2).choose_spec.choose_spec.choose_spec.1
  have key := stage_gysin_one_restriction_of_iso (m := d + 1) (c := d + 2) (s := 2)
    iota hiota α hα j hj hjα L ρ h₁ hₘ hc (by omega) σ hinv hzero hcoord
    ((hW 2).choose_spec.choose_spec.choose_spec.2) hemb
  -- The stage-two stability equivalence at equal stages is the identity.
  have hselfEq : borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D) 2 2 le_rfl =
      LinearEquiv.refl ℂ _ := by
    ext x
    rw [borelStabilityEquiv_apply, finiteModelInclusion_self,
      TopCat.singularCohomologyMap_id]
    rfl
  have hcomp0 : DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D) k : Type)) 0
        (1 : BorelCohomologyRing (ComplexPoint D) ℂ) =
      TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (borelApproximation (ComplexPoint D) 0)) := rfl
  have hunit : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D) 0 2 (by omega)).symm
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D) k : Type)) 0
          (1 : BorelCohomologyRing (ComplexPoint D) ℂ)) =
      TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (borelApproximation (ComplexPoint D) 2)) := by
    apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D) 0 2 (by omega)).injective
    exact (LinearEquiv.apply_symm_apply _ _).trans
      (hcomp0.trans
        ((TauCeti.singularCohomologyMap_singularCohomologyZeroOne _).symm.trans
          (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) (ComplexPoint D) 0 2
            (by omega) _).symm))
  rw [bettiOrientedGysinPushforward_complexOrientationData_eq_choose] at key
  rw [hselfEq] at key
  letI := (complexChartTauOrientation (d + 2) (borelApproximation (ComplexPoint D) 2)).choose
  letI := (complexChartTauOrientation (d + 1 + 2)
    (borelApproximation (ComplexPoint W) 2)).choose
  calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iota) hiota
        (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d)
          (Point.continuousMap iota) hiota hD hW 1)
      = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iota) hiota 2).hom
            (bettiOrientedGysinPushforward ℂ (2 * (d + 2)) (2 * (d + 1 + 2))
              (borelApproximation (ComplexPoint D) 2) (borelApproximation (ComplexPoint W) 2)
              (complexChartTauOrientation (d + 2)
                (borelApproximation (ComplexPoint D) 2)).choose_spec.choose
              (complexChartTauOrientation (d + 1 + 2)
                (borelApproximation (ComplexPoint W) 2)).choose_spec.choose
              (borelApproximationMap (Point.continuousMap iota) hiota 2) 0 2 (by omega)
              (TopCat.singularCohomologyZeroOne (k := ℂ)
                (TopCat.of (borelApproximation (ComplexPoint D) 2))))) := by
        rw [finiteBorelComplexGysin_one_apply_of_stage d (Point.continuousMap iota) hiota hD hW
            2 (by omega), hunit]
        exact borelCohomologyRingPullback_apply_of (Point.continuousMap iota) hiota 2 _
    _ = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom
            (equivariantFirstChernClass (ComplexPoint W') L ρ h₁ hₘ hc)) := by
        refine congrArg (DirectSum.of _ 2) ?_
        rw [borelRestriction_eq_singularCohomologyMap]
        exact key

end HodgeAtoms
