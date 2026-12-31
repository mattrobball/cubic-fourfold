module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Every finite Borel stage has a compact complex manifold structure of the indicated
fiber dimension plus the stage dimension. -/
def BorelStageComplexManifolds (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (d : ℕ) [ChartedSpace (Fin d → ℂ) F] : Prop :=
  ∀ s, ∃ (_ : T2Space (borelApproximation F s))
    (_ : CompactSpace (borelApproximation F s))
    (charts : ChartedSpace (Fin (d + s) → ℂ) (borelApproximation F s)),
    letI := charts
    IsManifold 𝓘(ℂ, Fin (d + s) → ℂ) ω (borelApproximation F s) ∧
    ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation F s) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ω
        (fun p : (Fin s → ℂ) × F =>
          let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation F s))

/-- Gysin pushforward along an equivariant map whose finite mixed spaces are compact complex
manifolds, in any nonnegative relative codimension, with coefficients in a commutative ring `R`. -/
@[blueprint "finite_borel_complex_gysin", no_expose]
def finiteBorelComplexGysin
    {R : Type} [CommRing R]
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e) :
    BorelCohomologyRing D R →ₗ[R] BorelCohomologyRing Y R := by
  classical
  refine DirectSum.toModule R ℕ _ fun k => ?_
  let s := k + 2 * (e - d)
  letI := (hD s).choose
  letI := (hD s).choose_spec.choose
  letI := (hD s).choose_spec.choose_spec.choose
  letI := (hD s).choose_spec.choose_spec.choose_spec.1
  letI := (hY s).choose
  letI := (hY s).choose_spec.choose
  letI := (hY s).choose_spec.choose_spec.choose
  letI := (hY s).choose_spec.choose_spec.choose_spec.1
  let oD := complexChartTauOrientation (d + s) (borelApproximation D s)
  let oY := complexChartTauOrientation (e + s) (borelApproximation Y s)
  letI := oD.choose
  letI := oY.choose
  let push := bettiOrientedGysinPushforward R (2 * (d + s)) (2 * (e + s))
    (borelApproximation D s) (borelApproximation Y s)
    oD.choose_spec.choose oY.choose_spec.choose (borelApproximationMap f hf s) k s (by dsimp [s]; omega)
  exact (DirectSum.lof R ℕ _ s).comp
    (push.comp (borelStabilityEquiv (ModuleCat.of R R) D k s (Nat.le_add_right _ _)).symm.toLinearMap)

end HodgeAtoms
