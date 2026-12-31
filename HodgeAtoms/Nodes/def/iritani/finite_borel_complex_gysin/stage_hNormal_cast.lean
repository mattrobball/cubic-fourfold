module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hfImm
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hNormal
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.tangent_range_cast
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_inclusion
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- Normal-space isomorphism for stage maps of a smooth embedding across finite model
inclusions, in the cast chart dimensions used by the Euler transport lemma. -/
theorem borelApproximationMap_tangentRange_mapQ_bijective_cast_stage
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} (hle : d ≤ e) [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e) :
    ∀ {s t : ℕ} (hst : s ≤ t),
      letI := (hF s).choose_spec.choose_spec.choose
      letI := (hF t).choose_spec.choose_spec.choose
      letI := (hF' s).choose_spec.choose_spec.choose
      letI := (hF' t).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation F' s))
        (show e + s = (e - d) + (d + s) by omega)) inferInstance
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation F' t))
        (show e + t = (e - d) + (d + t) by omega)) inferInstance
      ∀ p : borelApproximation F s, ∃ hcarry :
        ((borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hF' s).tangentRange
            p (by simp)) ≤
          ((borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hF' t).tangentRange
            (finiteModelInclusion F s t hst p) (by simp)).comap
            (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
              (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).toLinearMap,
      Function.Bijective
        (((borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hF' s).tangentRange
            p (by simp)).mapQ
          ((borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hF' t).tangentRange
            (finiteModelInclusion F s t hst p) (by simp))
          (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
            (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).toLinearMap
          hcarry) := by
  intro s t hst
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF t).choose_spec.choose_spec.choose
  letI := (hF' s).choose_spec.choose_spec.choose
  letI := (hF' t).choose_spec.choose_spec.choose
  letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation F' s))
    (show e + s = (e - d) + (d + s) by omega)) inferInstance
  letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation F' t))
    (show e + t = (e - d) + (d + t) by omega)) inferInstance
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hF t).choose_spec.choose_spec.choose_spec.1
  letI := (hF' s).choose_spec.choose_spec.choose_spec.1
  letI := (hF' t).choose_spec.choose_spec.choose_spec.1
  intro p
  exact exists_bijective_mapQ_tangentRange_cast (hF' s).choose_spec.choose_spec.choose
    (hF' t).choose_spec.choose_spec.choose (by omega) (by omega) (borelApproximationMap f hf s)
    (borelApproximationMap f hf t) (finiteModelInclusion F s t hst) (finiteModelInclusion F' s t hst)
    p (by simp) (borelApproximationMap_tangentRange_mapQ_bijective_stage hle f hf hfemb hF hF' hst p)
    (borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hF' s)
    (borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hF' t)

end HodgeAtoms
