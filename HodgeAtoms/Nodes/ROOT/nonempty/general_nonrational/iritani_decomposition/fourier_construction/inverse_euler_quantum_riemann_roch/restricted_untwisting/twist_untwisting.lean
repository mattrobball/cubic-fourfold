module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.operator_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) (𝒜 : InvertibleSheaf F.over.left)
  (h𝒜 : IsAmple F.over.left 𝒜) {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos)
  (degx : J → ℤ) (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)

/-- The operator of the normalized inverse Euler twist is invertible. -/
theorem qrrNormalizedTwist_operator_bijective :
    Function.Bijective (qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx W hW V).operator := by
  rw [qrrNormalizedTwist_operator]
  exact qrrOperator_bijective F (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
    degx pos _ _ _ _

/-- Every twisted J-function at an admissible input is the image under the operator of an untwisted
J-function at an admissible input. -/
theorem exists_untwisted_input {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    ∃ t' : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs,
      (qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx W hW V).operator
          ((qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx ∅ (Finset.notMem_empty 0)
            (fun α => absurd α.2 (Finset.notMem_empty α.1))).jFunction φ deg hφ t') =
        (qrrNormalizedTwist F 𝒜 h𝒜 pos hpos degx W hW V).jFunction φ deg hφ t := by
  obtain ⟨t', ht', h⟩ := jFamily_untwisting F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t.1 t.2
    (fun α hα => hW (hα ▸ α.2))
  refine ⟨⟨t', ht'⟩, Subtype.ext (funext fun n => ?_)⟩
  rw [qrrNormalizedTwist_operator, qrrNormalizedTwist_jFunction_val]
  refine (qrrOperator_apply_val F pos degx (novikovDegree F)
    (energyOnEffectiveNumericalClasses F.over.hom 𝒜) _ _ _ _ _ n).trans ?_
  rw [qrrNormalizedTwist_jFunction_val]
  exact h n

end HodgeAtoms.QRR
