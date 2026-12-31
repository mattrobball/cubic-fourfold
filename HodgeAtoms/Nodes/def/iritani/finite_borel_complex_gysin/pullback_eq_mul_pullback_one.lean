module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_betti_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.euler_stability_lift
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- **Self-intersection for a finite Borel Gysin pushforward in arbitrary codimension,
all degrees.** Let `f : D → Y` be a continuous equivariant map between spaces with finite Borel
stage complex manifold structures in complex chart dimensions `d` and `e`, `d < e`, whose stage
maps are bundled smooth embeddings, holomorphic immersions, with holomorphic finite model
inclusions commuting with the stage maps, exact on ranges, inducing normal-space isomorphisms,
and whose stage-`s` Borel approximation maps are closed embeddings at every stage `s`. Then for every Borel cohomology class `q` on `D` with complex coefficients, the Borel
pullback along `f` of the finite Borel complex Gysin pushforward of `q` along `f` is `q` times
the pullback along `f` of the pushforward of `1` (the equivariant Euler class representative). -/
theorem finiteBorelComplexGysin_pullback_eq_mul_pullback_one_general {D Y : Type}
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
    (hembAll : ∀ s : ℕ,
      Topology.IsClosedEmbedding (borelApproximationMap f hf s)) :
    ∀ q : BorelCohomologyRing D ℂ,
    borelCohomologyRingPullback (R := ℂ) f hf
        (finiteBorelComplexGysin (R := ℂ) d e hle f hf hD hY q) =
      q * borelCohomologyRingPullback (R := ℂ) f hf
        (finiteBorelComplexGysin (R := ℂ) d e hle f hf hD hY 1) := by
  intro q
  induction q using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]
  | of k a =>
    letI := (hD (k + 2 * (e - d))).choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (k + 2 * (e - d))).choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + (k + 2 * (e - d))) (borelApproximation D (k + 2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))).choose
    have hemb := hembAll (k + 2 * (e - d))
    have hcup := bettiOrientedGysin_selfIntersection_general_complex
      (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d)))) (e - d) (by omega)
      (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
      (complexChartTauOrientation (d + (k + 2 * (e - d)))
        (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
      (complexChartTauOrientation (e + (k + 2 * (e - d)))
        (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
      (borelApproximationMap f hf (k + 2 * (e - d)))
      hemb
      k ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) (by omega)).symm a)
    letI := (hD (2 * (e - d))).choose
    letI := (hD (2 * (e - d))).choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (2 * (e - d))).choose
    letI := (hY (2 * (e - d))).choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + (2 * (e - d))) (borelApproximation D (2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + (2 * (e - d))) (borelApproximation Y (2 * (e - d)))).choose
    have keyS' : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf (k + 2 * (e - d))) (2 * (e - d))).hom
          (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
          (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
          (complexChartTauOrientation (d + (k + 2 * (e - d)))
            (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (k + 2 * (e - d)))
            (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (k + 2 * (e - d))) 0 (2 * (e - d)) (by omega)
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (borelApproximation D (k + 2 * (e - d)))))) =
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D (2 * (e - d)) (k + 2 * (e - d))
          (by omega)).symm
          ((borelRestriction (ModuleCat.of ℂ ℂ) f hf (2 * (e - d))).hom
            (bettiOrientedGysinPushforward ℂ (2 * (d + (2 * (e - d)))) (2 * (e + (2 * (e - d))))
          (borelApproximation D (2 * (e - d))) (borelApproximation Y (2 * (e - d)))
          (complexChartTauOrientation (d + (2 * (e - d)))
            (borelApproximation D (2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (2 * (e - d)))
            (borelApproximation Y (2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (2 * (e - d))) 0 (2 * (e - d)) (by omega)
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (borelApproximation D (2 * (e - d)))))))) := by
      rw [borelRestriction_eq_singularCohomologyMap]
      exact finiteBorelComplexGysin_euler_stabilityLift d e hle hde f hf hD hY hfEmb hfEmbMap
        hfImm hinclDiff hcomm hexact hNormal k
    have hcup' : (borelRestriction (ModuleCat.of ℂ ℂ) f hf (k + 2 * (e - d))).hom
          (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
          (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
          (complexChartTauOrientation (d + (k + 2 * (e - d)))
            (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (k + 2 * (e - d)))
            (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (k + 2 * (e - d))) k (k + 2 * (e - d)) (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) (by omega)).symm a)) =
        (TopCat.of (borelApproximation D (k + 2 * (e - d)))).singularCup ℂ ((λ_ _).inv)
          ((λ_ _).hom) k (2 * (e - d)) (k + 2 * (e - d)) (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) (by omega)).symm a)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf (k + 2 * (e - d))) (2 * (e - d))).hom
            (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
          (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
          (complexChartTauOrientation (d + (k + 2 * (e - d)))
            (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (k + 2 * (e - d)))
            (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (k + 2 * (e - d))) 0 (2 * (e - d)) (by omega)
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (borelApproximation D (k + 2 * (e - d))))))) := by
      rw [borelRestriction_eq_singularCohomologyMap]
      exact hcup
    have hstage := finiteBorelComplexGysin_apply_of_stage_general d e hle f hf hD hY
      k a (k + 2 * (e - d)) rfl
    have hpull := borelCohomologyRingPullback_apply_of f hf (k + 2 * (e - d))
      (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
          (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
          (complexChartTauOrientation (d + (k + 2 * (e - d)))
            (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (k + 2 * (e - d)))
            (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (k + 2 * (e - d))) k (k + 2 * (e - d)) (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) (by omega)).symm a))
    rw [← DirectSum.lof_eq_of ℂ, hstage, hpull,
      finiteBorelComplexGysin_pullback_one d e hle f hf hD hY,
      DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.of_mul_of, borelCohomologyGRing_mul, borelCup_apply, hcup', keyS']

end HodgeAtoms
