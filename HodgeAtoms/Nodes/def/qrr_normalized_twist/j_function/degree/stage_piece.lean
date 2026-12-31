module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.LoopStage
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.degree.api
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
  (degx : J → ℤ) (pos : J → ℕ)

/-- The graded piece of a stage of the loop module. -/
abbrev StagePiece (n : ℕ) (w : ℤ) : Submodule ℂ (Stage ω degx pos n) :=
  TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece (filtration ω degx pos n) w

/-- The class of `Q^d` in a stage lies in degree `degΓ d`. -/
theorem stagePiece_monomial (n : ℕ) (d : Γ) :
    Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) ∈
      StagePiece degΓ ω degx pos n (degΓ d) := by
  have h := polyMonomial_mem (Γ := Γ) degx degΓ (0 : ℕ) d
  have h0 : (-2 * ((0 : ℕ) : ℤ) + degΓ d) = degΓ d := by norm_num
  rw [h0] at h
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ h

end HodgeAtoms.QRR
