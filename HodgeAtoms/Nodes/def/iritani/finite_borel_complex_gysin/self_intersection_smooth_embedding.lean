module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.pullback_eq_mul_pullback_one
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hfEmb
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hfImm
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hNormal_cast
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_comm_exact
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_incl_contMDiff
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_cup_graded_comm

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- **Finite Borel Gysin self-intersection for a smooth embedding.** For an
equivariant holomorphic smooth embedding `f : F → W` of complex manifolds of
dimensions `d < e`, with finite Borel stage complex manifold structures on
source and target, the Borel pullback along `f` of the finite Borel complex
Gysin pushforward of any class `x` along `f` is the pullback of the
pushforward of `1` times `x`. The stage maps are closed embeddings because
the Borel stage structures have compact Hausdorff stages. -/
theorem finiteBorelComplexGysin_selfIntersection_smoothEmbedding {F W : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (d e : ℕ) (hle : d ≤ e) (hde : d < e)
    [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω W]
    (f : C(F, W)) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hW : BorelStageComplexManifolds W e) :
    ∀ x : BorelCohomologyRing F ℂ,
      borelCohomologyRingPullback (R := ℂ) f hf
          (finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW x) =
        borelCohomologyRingPullback (R := ℂ) f hf
            (finiteBorelComplexGysin (R := ℂ) d e hle f hf hF hW 1) * x := by
  intro x
  have hembAll : ∀ s : ℕ, Topology.IsClosedEmbedding (borelApproximationMap f hf s) := by
    intro s
    letI := (hF s).choose
    letI := (hF s).choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    letI := (hW s).choose
    letI := (hW s).choose_spec.choose
    letI := (hW s).choose_spec.choose_spec.choose
    letI := (hW s).choose_spec.choose_spec.choose_spec.1
    have hembC := borelApproximationMap_isSmoothEmbedding_stage f hf hfemb hF hW s
    have hclosed : IsClosedMap (borelApproximationMap f hf s) := by
      intro t ht
      exact (ht.isCompact.image hembC.contMDiff.continuous).isClosed
    exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hembC.contMDiff.continuous hembC.isEmbedding.injective hclosed
  refine (finiteBorelComplexGysin_pullback_eq_mul_pullback_one_general d e hle hde f hf hF hW
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hembAll x).trans ?_
  · intro n
    exact borelApproximationMap_smoothEmbedding_stage_real f hf hfemb hF hW n
  · intro n y
    exact borelApproximationMap_smoothEmbedding_stage_real_apply f hf hfemb hF hW n y
  · intro n
    exact borelApproximationMap_isImmersion_cast_stage hle f hf hfemb hF hW n
  · intro s t hst
    exact contMDiff_finiteModelInclusion_stage hW hst
  · intro s t hst y
    exact finiteModelInclusion_borelApproximationMap_comm f hf hst y
  · intro s t hst
    exact range_borelApproximationMap_eq_preimage_finiteModelInclusion f hf hst
  · intro s t hst
    exact borelApproximationMap_tangentRange_mapQ_bijective_cast_stage hle f hf hfemb hF hW hst
  · rw [finiteBorelComplexGysin_pullback_one d e hle f hf hF hW]
    induction x using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp only [add_mul, mul_add, hy, hz]
    | of k a =>
      rw [← DirectSum.lof_eq_of ℂ, borelCohomologyRing_lof_gradedComm]
      have hsign : ((-1 : ℤ) ^ (2 * (e - d) * k)) = 1 := by
        have h2 : (2 * (e - d) * k) = 2 * ((e - d) * k) := by ring
        rw [h2, pow_mul]
        norm_num
      rw [hsign, one_zsmul]

end HodgeAtoms
