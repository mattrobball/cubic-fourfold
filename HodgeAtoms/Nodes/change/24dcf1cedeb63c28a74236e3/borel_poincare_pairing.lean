module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».point_borel_stage

@[expose] public noncomputable section

namespace HodgeAtoms.EquivariantLoop

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)

/-- The `T`-equivariant pushforward `p_*^T : H_T^*(Y; ℂ) → H_T^*(pt; ℂ)` of a compact complex
manifold of dimension `m` to the point. -/
@[blueprint "borel_pushforward_to_point"]
def borelPushforwardToPoint :
    BorelCohomologyRing Y ℂ →ₗ[ℂ] BorelCohomologyRing PUnit.{1} ℂ :=
  letI := pointChartedSpace
  finiteBorelComplexFibreIntegration m 0 (Nat.zero_le m)
    (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) hY pointBorelStageComplexManifolds

/-- The `T`-equivariant Poincaré pairing `⟨α, β⟩_{Y,T} = p_*^T(α ∪ β)` on `H_T^*(Y; ℂ)`. -/
def borelPoincarePairing :
    BorelCohomologyRing Y ℂ →ₗ[ℂ] BorelCohomologyRing Y ℂ →ₗ[ℂ]
      BorelCohomologyRing PUnit.{1} ℂ :=
  (LinearMap.mul ℂ (BorelCohomologyRing Y ℂ)).compr₂ (borelPushforwardToPoint m hY)

/-- Evaluation of the Borel pairing is pushforward of the cup product. -/
theorem borelPoincarePairing_apply (a b : BorelCohomologyRing Y ℂ) :
    borelPoincarePairing m hY a b = borelPushforwardToPoint m hY (a * b) :=
  LinearMap.compr₂_apply (LinearMap.mul ℂ (BorelCohomologyRing Y ℂ))
    (borelPushforwardToPoint m hY) a b

end HodgeAtoms.EquivariantLoop
