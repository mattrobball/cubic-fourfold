module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import TauCeti.Geometry.Manifold.Complex.Immersion

public noncomputable section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- The real bundled smooth embedding of a finite Borel stage map induced by a holomorphic
smooth embedding, for any finite Borel stage complex manifold structures on source and
target. -/
def borelApproximationMap_smoothEmbedding_stage_real
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e)
    (n : ℕ) :
    letI := (hF n).choose_spec.choose_spec.choose
    letI := (hF' n).choose_spec.choose_spec.choose
    TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (e + n) → ℂ) ∞
      (borelApproximation F n) (borelApproximation F' n) := by
  letI := (hF n).choose_spec.choose_spec.choose
  letI := (hF' n).choose_spec.choose_spec.choose
  letI := (hF n).choose
  letI := (hF n).choose_spec.choose
  letI := (hF n).choose_spec.choose_spec.choose_spec.1
  letI := (hF' n).choose
  letI := (hF' n).choose_spec.choose
  letI := (hF' n).choose_spec.choose_spec.choose_spec.1
  have hembC := borelApproximationMap_isSmoothEmbedding_stage f hf hfemb hF hF' n
  have hreal : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (e + n) → ℂ) ∞
      (borelApproximationMap f hf n) := by
    have h1 := ((TauCeti.isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable
      (by simp)).mp hembC).1
    simp only [modelWithCornersSelf_restrictScalars] at h1
    exact h1.of_le (by simp)
  exact TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ hreal

/-- The underlying map of the real bundled stage smooth embedding is the stage map
induced by the original embedding. -/
theorem borelApproximationMap_smoothEmbedding_stage_real_apply
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e)
    (n : ℕ) :
    letI := (hF n).choose_spec.choose_spec.choose
    letI := (hF' n).choose_spec.choose_spec.choose
    ∀ x : borelApproximation F n,
      borelApproximationMap_smoothEmbedding_stage_real f hf hfemb hF hF' n x =
        borelApproximationMap f hf n x := by
  letI := (hF n).choose_spec.choose_spec.choose
  letI := (hF' n).choose_spec.choose_spec.choose
  intro x
  exact TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

end HodgeAtoms
