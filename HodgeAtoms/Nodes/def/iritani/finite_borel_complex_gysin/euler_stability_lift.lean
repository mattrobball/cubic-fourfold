module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.euler_transport_plain
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.instLinear

namespace HodgeAtoms

/-- Stability lift of the Euler representative: the stage `k + 2 * (e - d)` restriction
of the stage Gysin pushforward of the unit class, in the plain output degree
`2 * (e - d)`, is the stability lift of its stage `2 * (e - d)` representative. -/
theorem finiteBorelComplexGysin_euler_stabilityLift {D Y : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e) (hde : d < e)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (hfEmb : ∀ n, letI := (hD n).choose_spec.choose_spec.choose
      letI := (hY n).choose_spec.choose_spec.choose
      TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (e + n) → ℂ) ∞
        (borelApproximation D n) (borelApproximation Y n))
    (hfEmbMap : ∀ n x, hfEmb n x = borelApproximationMap f hf n x)
    (hfImm : ∀ n, letI := (hD n).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun m => ChartedSpace (Fin m → ℂ) (borelApproximation Y n))
        (show e + n = (e - d) + (d + n) by omega)) (hY n).choose_spec.choose_spec.choose
      Manifold.IsImmersion 𝓘(ℂ, Fin (d + n) → ℂ)
        𝓘(ℂ, Fin ((e - d) + (d + n)) → ℂ) ω (borelApproximationMap f hf n))
    (hinclDiff : ∀ {s t : ℕ} (hst : s ≤ t),
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY t).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (hY t).choose_spec.choose_spec.choose_spec.1
      ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
        (finiteModelInclusion Y s t hst))
    (hcomm : ∀ {s t : ℕ} (hst : s ≤ t) (x : borelApproximation D s),
      finiteModelInclusion Y s t hst (borelApproximationMap f hf s x) =
        borelApproximationMap f hf t (finiteModelInclusion D s t hst x))
    (hexact : ∀ {s t : ℕ} (hst : s ≤ t), Set.range (borelApproximationMap f hf s) =
      (finiteModelInclusion Y s t hst) ⁻¹' Set.range (borelApproximationMap f hf t))
    (hNormal : ∀ {s t : ℕ} (hst : s ≤ t),
      letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD t).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY t).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y s))
        (show e + s = (e - d) + (d + s) by omega)) inferInstance
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y t))
        (show e + t = (e - d) + (d + t) by omega)) inferInstance
      ∀ p : borelApproximation D s, ∃ hcarry :
      ((hfImm s).tangentRange p (by simp)) ≤
        ((hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp)).comap
          (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
            ⇑(finiteModelInclusion Y s t hst) (borelApproximationMap f hf s p)).toLinearMap,
      Function.Bijective (((hfImm s).tangentRange p (by simp)).mapQ
        ((hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp))
        (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
          ⇑(finiteModelInclusion Y s t hst) (borelApproximationMap f hf s p)).toLinearMap hcarry))
    (k : ℕ) :
    letI := (hD (2 * (e - d))).choose
    letI := (hD (2 * (e - d))).choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (2 * (e - d))).choose
    letI := (hY (2 * (e - d))).choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + 2 * (e - d))
      (borelApproximation D (2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + 2 * (e - d))
      (borelApproximation Y (2 * (e - d)))).choose
    letI := (hD (k + 2 * (e - d))).choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (k + 2 * (e - d))).choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + (k + 2 * (e - d)))
      (borelApproximation D (k + 2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + (k + 2 * (e - d)))
      (borelApproximation Y (k + 2 * (e - d)))).choose
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap f hf (k + 2 * (e - d))) (2 * (e - d))).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
        (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
        (complexChartTauOrientation (d + (k + 2 * (e - d)))
          (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
        (complexChartTauOrientation (e + (k + 2 * (e - d)))
          (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
        (borelApproximationMap f hf (k + 2 * (e - d))) 0 (2 * (e - d)) (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (borelApproximation D (k + 2 * (e - d)))))) =
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D (2 * (e - d)) (k + 2 * (e - d)) (by omega)).symm
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap f hf (2 * (e - d))) (2 * (e - d))).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + 2 * (e - d))) (2 * (e + 2 * (e - d)))
        (borelApproximation D (2 * (e - d))) (borelApproximation Y (2 * (e - d)))
        (complexChartTauOrientation (d + 2 * (e - d))
          (borelApproximation D (2 * (e - d)))).choose_spec.choose
        (complexChartTauOrientation (e + 2 * (e - d))
          (borelApproximation Y (2 * (e - d)))).choose_spec.choose
        (borelApproximationMap f hf (2 * (e - d))) 0 (2 * (e - d)) (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (borelApproximation D (2 * (e - d))))))) := by
  have htr := finiteBorelComplexGysin_euler_transport_plain d e hle hde f hf hD hY hfEmb hfEmbMap
    hfImm hinclDiff hcomm hexact hNormal k (2 * (e - d)) rfl
  have hsq : finiteModelInclusion D (2 * (e - d)) (k + 2 * (e - d)) (by omega) ≫
        borelApproximationMap f hf (k + 2 * (e - d)) =
      borelApproximationMap f hf (2 * (e - d)) ≫
        finiteModelInclusion Y (2 * (e - d)) (k + 2 * (e - d)) (by omega) := by
    ext x
    exact (hcomm (by omega) x).symm
  apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D (2 * (e - d)) (k + 2 * (e - d))
    (by omega)).injective
  rw [borelStabilityEquiv_apply,
    ← TopCat.singularCohomologyMap_comp_apply, hsq,
    TopCat.singularCohomologyMap_comp_apply, htr,
    TauCeti.singularCohomologyMap_singularCohomologyZeroOne]
  exact (LinearEquiv.apply_symm_apply _ _).symm

end HodgeAtoms
