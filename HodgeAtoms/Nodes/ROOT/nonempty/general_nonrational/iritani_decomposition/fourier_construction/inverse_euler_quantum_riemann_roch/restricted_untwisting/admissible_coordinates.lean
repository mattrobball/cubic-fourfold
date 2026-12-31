module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopPositive
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_membership
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)
  {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
  (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I]
  (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
  (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))

noncomputable local instance : Ring (CohomologyRing F) :=
  @DirectSum.ring ℕ _ (cohomologyPart F) _ _
    (HodgeAtoms.singularCohomologyGRing (TopCat.of (ComplexPoint F.over)) ℂ)
noncomputable local instance : AddCommGroup (CohomologyRing F) := Ring.toAddCommGroup
noncomputable local instance : @Module ℂ (CohomologyRing F) _ Ring.toAddCommGroup.toAddCommMonoid :=
  Algebra.toModule

include hφ in
/-- The coordinate along `φ_a z^k` of a family of degree `2` has the parity of `φ_a`. -/
theorem loopCoord_mem_stageParity (y : ∀ n, LoopStage ω degx pos (CohomologyRing F) n)
    (hy : y ∈ loopDegree degΓ ω degx pos (cohomologyPart F) 2) (n : ℕ) (k : ℤ) (a : I) :
    loopCoord ω degx pos φ n k a (y n) ∈
      stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2) := by
  rw [mem_loopDegree_iff] at hy
  refine mem_stageParity degΓ ω degx pos ?_
    (loopCoord_mem_quotientPiece F degΓ ω degx pos φ deg hφ n 2 _ (hy.2 n) k a)
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mpr ?_
  change (2 - (deg a : ℤ) - 2 * k) % 2 = (deg a : ℤ) % 2
  omega

/-- The coordinates of an admissible input: small, and zero at negative powers of `z`. -/
theorem input_coordinates (t : loop degΓ ω degx pos (cohomologyPart F))
    (ht : t ∈ loopPositive degΓ ω degx pos (cohomologyPart F) ∧
      t.1 ∈ loopDegree degΓ ω degx pos (cohomologyPart F) 2 ∧ t.1 0 = 0) (n : ℕ) :
    (∀ (k : ℕ) a, loopCoord ω degx pos φ n (k : ℤ) a (t.1 n) ∈ stageSmall ω degx pos n) ∧
      ∀ (q : ℕ) b, loopCoord ω degx pos φ n (-(q : ℤ) - 1) b (t.1 n) = 0 := by
  obtain ⟨hp, hd, h0⟩ := ht
  rw [mem_loopDegree_iff] at hd
  refine ⟨fun k a => ?_, fun q b => ?_⟩
  · refine stageSmall_of_transition ω degx pos
      (fun n => loopCoord ω degx pos φ n (k : ℤ) a (t.1 n)) (fun m => ?_) ?_ n
    · exact (loopCoord_loopTransition ω degx pos φ m k a (t.1 (m + 1))).symm.trans
        (congrArg _ (hd.1 m))
    · exact (congrArg _ h0).trans (map_zero _)
  · exact (mem_loopStagePositive_iff ω degx pos φ n (t.1 n)).mp
      ((mem_loopPositive_iff degΓ ω degx pos (cohomologyPart F) t).mp hp n) _ (by omega) b

end HodgeAtoms.QRR
