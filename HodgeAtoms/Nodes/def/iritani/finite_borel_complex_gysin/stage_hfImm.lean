module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- The stage map induced by a holomorphic smooth embedding is a holomorphic immersion
for the cast chart structure on the target stage in dimension `(e - d) + (d + n)`. -/
theorem borelApproximationMap_isImmersion_cast_stage
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} (hle : d ≤ e) [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e)
    (n : ℕ) :
    letI := (hF n).choose_spec.choose_spec.choose
    letI := cast (congrArg (fun m => ChartedSpace (Fin m → ℂ) (borelApproximation F' n))
      (show e + n = (e - d) + (d + n) by omega)) (hF' n).choose_spec.choose_spec.choose
    Manifold.IsImmersion 𝓘(ℂ, Fin (d + n) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + n)) → ℂ) ω
      (borelApproximationMap f hf n) := by
  letI := (hF n).choose_spec.choose_spec.choose
  letI := cast (congrArg (fun m => ChartedSpace (Fin m → ℂ) (borelApproximation F' n))
    (show e + n = (e - d) + (d + n) by omega)) (hF' n).choose_spec.choose_spec.choose
  letI := (hF n).choose
  letI := (hF n).choose_spec.choose
  letI := (hF n).choose_spec.choose_spec.choose_spec.1
  letI := (hF' n).choose
  letI := (hF' n).choose_spec.choose
  letI := (hF' n).choose_spec.choose_spec.choose
  letI := (hF' n).choose_spec.choose_spec.choose_spec.1
  have hemb := borelApproximationMap_isSmoothEmbedding_stage f hf hfemb hF hF' n
  have eImm : Manifold.IsImmersion 𝓘(ℂ, Fin (d + n) → ℂ) 𝓘(ℂ, Fin (e + n) → ℂ) ω
        (borelApproximationMap f hf n) =
      Manifold.IsImmersion 𝓘(ℂ, Fin (d + n) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + n)) → ℂ) ω
        (borelApproximationMap f hf n) := by
    congr 1
    all_goals
      first
        | exact cast_heq _ _
        | exact (cast_heq _ _).symm
        | (rw [show e + n = (e - d) + (d + n) by omega])
        | (congr 1; exact congrArg Fin (show e + n = (e - d) + (d + n) by omega))
        | (congr 1; exact congrArg (fun m => Fin m → ℂ) (show e + n = (e - d) + (d + n) by omega))
        | exact congrArg (fun m => Fin m → ℂ) (show e + n = (e - d) + (d + n) by omega)
        | exact HEq.rfl
        | rfl
  exact Eq.mp eImm hemb.isImmersion

end HodgeAtoms
