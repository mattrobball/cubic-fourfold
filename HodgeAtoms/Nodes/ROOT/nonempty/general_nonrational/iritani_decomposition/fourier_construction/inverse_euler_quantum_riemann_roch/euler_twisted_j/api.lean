module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_twisted_j
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.TwoSidedIdeal.Instances
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.QRR
open HodgeAtoms.Stack
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

section LaurentFiltrationApi

variable {Γ J : Type} [AddCommMonoid Γ]

/-- Unfolding equation for `laurentPolyDegree`. -/
theorem laurentPolyDegree_def (degΓ : Γ →+ ℤ) (degx : J → ℤ) (i : LaurentPolyIndex Γ degx) :
    laurentPolyDegree degΓ degx i =
      2 * i.1.1 + degΓ i.1.2 + i.2.1.sum (fun j n => (n : ℤ) * degx j) +
        ∑ j ∈ i.2.2, degx j := by
  rfl

/-- Unfolding equation for `laurentStageTransition`. -/
theorem laurentStageTransition_def (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) :
    laurentStageTransition ω degx pos n =
      Ideal.Quotient.factorₐ ℂ (laurentFiltration_descending ω degx pos n) := by
  calc
    laurentStageTransition ω degx pos n = eulerStageTransition ω degx pos n := rfl
    _ = Ideal.Quotient.factorₐ ℂ (laurentFiltration_descending ω degx pos n) :=
      eulerStageTransition_def ω degx pos n

/-- Unfolding equation for `laurentSeriesTransition`. -/
theorem laurentSeriesTransition_apply (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ)
    (f : LaurentSeries (LaurentStage ω degx pos (n + 1))) :
    laurentSeriesTransition ω degx pos n f = f.map (laurentStageTransition ω degx pos n) := by
  show eulerLaurentTransition ω degx pos n f = f.map (laurentStageTransition ω degx pos n)
  rw [eulerLaurentTransition_apply, laurentStageTransition_def, eulerStageTransition_def]

end LaurentFiltrationApi

/-- Unfolding equation for `laurentLoopStagePositive`: the positive part (nonnegative powers of
`z`) of the `(Q, x)`-only loop stage is `eulerLoopStagePositive`. -/
theorem laurentLoopStagePositive_def {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) :
    laurentLoopStagePositive ω degx pos H n = eulerLoopStagePositive ω degx pos H n := by
  rfl

section EulerTwistedJApi

variable (F : SmoothProjectiveComplexVariety)

/-- Unfolding equation for `eulerTwistedCorrelator`. -/
theorem eulerTwistedCorrelator_def (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap) :
    eulerTwistedCorrelator F W hW V n b d =
      (HodgeAtoms.inverseEulerTwistedCorrelator F W hW V n b).2 d := by
  rfl

/-- Unfolding equation for `eulerTwistedJStage`. -/
theorem eulerTwistedJStage_def (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) (n : ℕ)
    (t : LaurentLoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n)
    (ht : laurentLoopStageAdmissible (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n t) :
    eulerTwistedJStage F 𝒜 h𝒜 pos degx W hW V φ deg hφ n t ht =
      eulerJStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id (effectiveNumericalCurveClasses F.over.hom))
        (fun m d a k => eulerTwistedCorrelator F W hW V m k d a)
        φ deg
        (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i))
        (fun _ => 1) n t := by
  rfl

/-- Unfolding equation for `rescaledNormalizedJStage`. -/
theorem rescaledNormalizedJStage_def (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) (n : ℕ)
    (t : LaurentLoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n)
    (ht : laurentLoopStageAdmissible (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n t) :
    rescaledNormalizedJStage F 𝒜 h𝒜 pos degx W hW V φ deg hφ n t ht =
      eulerJStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id (effectiveNumericalCurveClasses F.over.hom))
        (fun m d a k => polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k))
        φ deg
        (fun i => invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i))
        (fun d => eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) n t := by
  rfl

end EulerTwistedJApi

end HodgeAtoms.QRR
