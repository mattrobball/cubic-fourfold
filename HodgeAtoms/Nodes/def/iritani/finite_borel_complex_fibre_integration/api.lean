module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration
import all HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Finite Borel fibre integration in terms of the degree-wise stage maps: in degree `k` it is
zero when `k < 2 * (d - e)`, and otherwise, with `t = k - 2 * (d - e)`, it is the degree-`t`
inclusion composed with the target Borel stability equivalence for `Y` (from degree `t` at
stage `k` to degree `t`), the stage-`k` oriented Gysin pushforward of
`borelApproximationMap f hf k` with respect to the complex-chart orientations on the Borel
approximations of complex dimensions `d + k` and `e + k` (from degree `k` to degree `t`), and
the inverse of the source Borel stability equivalence for `D` at stage `k`. The degree drop
is `2 * (d - e)`, twice the difference of the complex dimensions of the source and the target,
not a codimension of `f`. -/
theorem finiteBorelComplexFibreIntegration_def {R : Type} [CommRing R] {D Y : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : e ≤ d)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e) :
    finiteBorelComplexFibreIntegration d e hle f hf hD hY =
      DirectSum.toModule R ℕ (BorelCohomologyRing Y R)
        (fun k => if hk : 2 * (d - e) ≤ k then (by
          letI := (hD k).choose
          letI := (hD k).choose_spec.choose
          letI := (hD k).choose_spec.choose_spec.choose
          letI := (hD k).choose_spec.choose_spec.choose_spec.1
          letI := (hY k).choose
          letI := (hY k).choose_spec.choose
          letI := (hY k).choose_spec.choose_spec.choose
          letI := (hY k).choose_spec.choose_spec.choose_spec.1
          letI := complexChartRealCharts (d + k) (borelApproximation D k)
          letI := complexChartRealCharts (e + k) (borelApproximation Y k)
          let t := k - 2 * (d - e)
          let push := bettiOrientedGysinPushforward R (2 * (d + k)) (2 * (e + k))
            (borelApproximation D k) (borelApproximation Y k)
            (complexChartTauOrientationData (d + k) (borelApproximation D k))
            (complexChartTauOrientationData (e + k) (borelApproximation Y k))
            (borelApproximationMap f hf k) k t
            (by dsimp [t]; omega)
          -- source/target Borel stability isomorphisms, in domain-to-codomain order
          let src := (borelStabilityEquiv (ModuleCat.of R R) D k k le_rfl).symm.toLinearMap
          let tgt := (borelStabilityEquiv (ModuleCat.of R R) Y t k (Nat.sub_le _ _)).toLinearMap
          exact (DirectSum.lof R ℕ _ t).comp (tgt.comp (push.comp src))
        ) else 0) := by
  rfl

end HodgeAtoms
