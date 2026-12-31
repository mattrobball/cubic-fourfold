module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import TauCeti.RingTheory.GradedAlgebra.Quotient
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)











theorem stageTransition_projection (n : ℕ) (a : coefficientRing degΓ ω degx pos) :
    stageTransition ω degx pos n (stageProjection degΓ ω degx pos (n + 1) a) =
      stageProjection degΓ ω degx pos n a := by
  induction a using degreewiseCompletion_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hof w x =>
    obtain ⟨g, h1, h2⟩ := degreewiseCompletion_exists_rep_succ
      (polyQuotientData degΓ ω degx pos) n w x
    rw [stageProjection_of degΓ ω degx pos (n + 1) w x g h1,
      stageProjection_of degΓ ω degx pos n w x g h2]
    rfl


end HodgeAtoms.QRR
