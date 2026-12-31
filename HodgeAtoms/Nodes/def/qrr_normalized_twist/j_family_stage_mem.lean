module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.qrrAdmissibleCompletion
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.j_stage
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.defs.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.snd_H
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_degree.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.dual_vectors_mem
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)

/-- At an admissible input the twisted J-function has degree `2` in the loop module:
each stage component lies in the degree-`2` part of the stage. -/
theorem jFamily_stage_mem (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : variableLoop F 𝒜 pos degx)
    (ht : t ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (n : ℕ) :
    jFamily F 𝒜 pos degx hW V
        (fun m d a k => (qrrTwistedCorrelator F W hW V m k).2 d a) φ deg t.1 n ∈
      loopStageDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (cohomologyPart F) n 2 := by
  classical
  rw [jFamily_def_degree]
  have ht2 : t.1 n ∈ loopStageDegree (novikovDegree F)
      (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F) n 2 :=
    ((mem_loopDegree_iff (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos (cohomologyPart F) 2 t.1).mp ht.2.1).2 n
  have hchoose : (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose =
      TopologicalSpace.dim F.over.left := by
    have hsm := (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
    let _ : SmoothOfRelativeDimension
        (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose F.structureMap := hsm
    exact (AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq (f := F.structureMap)
      (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose).symm
  have hH : ∀ (m' : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin m' → ℕ)
      (i' : Fin m' → I) (p : ℕ),
      ((qrrTwistedCorrelator F W hW V m' k).2 d (fun l => φ (i' l))).coeff p ≠ 0 →
        (∑ l, (deg (i' l) : ℤ)) + 2 * (∑ l, (k l : ℤ)) + 2 * (p : ℤ) =
          2 * ((TopologicalSpace.dim F.over.left : ℤ) - 3 + (m' : ℤ)) + novikovDegree F d := by
    intro m' d k i' p hp
    by_contra hne
    apply hp
    refine qrrTwistedCorrelator_snd_coeff_eq_zero_of_degree_ne F hW V m' d k
      (fun l => deg (i' l)) (fun l => φ (i' l)) (fun l => hφ (i' l)) p ?_
    rw [hchoose]
    exact hne
  exact jStage_mem_loopStageDegree (F := F) (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos φ deg hφ (dualVectors F φ)
    (fun j => (twistCohomologyClass F hW V (-1)).coeff j)
    (fun i₀ => dualVectors_mem_summand F φ deg hφ i₀)
    (fun j => twistCohomologyClass_neg_coeff_mem F hW V j)
    (fun m d a k => (qrrTwistedCorrelator F W hW V m k).2 d a)
    hH (twistCohomologyClass F hW V (-1)).natDegree n (t.1 n) ht2

end HodgeAtoms.QRR
