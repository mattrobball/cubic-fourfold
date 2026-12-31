module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopPositive
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_membership
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api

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
/-- The coordinates of a homogeneous element of a stage are homogeneous. -/
theorem loopCoord_mem_quotientPiece (n : ℕ) (w : ℤ) (t : LoopStage ω degx pos (CohomologyRing F) n)
    (ht : t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w) (k : ℤ) (a : I) :
    loopCoord ω degx pos φ n k a t ∈ TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n) (w - (deg a : ℤ) - 2 * k) := by
  classical
  rw [loopStageDegree_eq_span] at ht
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨i, x, f, hx, hf, rfl⟩ := h
    rw [loopCoord_tmul]
    by_cases hi : deg a = i
    · subst hi
      exact Submodule.smul_mem _ _ (hf k)
    · rw [DirectSum.summand_def] at hx
      obtain ⟨y, rfl⟩ := hx
      have h0 : φ.repr (DirectSum.lof ℂ ℕ (cohomologyPart F) i y) a = 0 :=
        gradedBasis_repr_of_ne φ deg (fun j => by
          have h := hφ j
          rw [DirectSum.summand_def] at h
          obtain ⟨z, hz⟩ := h
          exact ⟨z, hz.symm⟩) i y a hi
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

include hφ in
/-- An element of a stage with homogeneous coordinates is homogeneous. -/
theorem mem_loopStageDegree_of_loopCoord (n : ℕ) (w : ℤ)
    (t : LoopStage ω degx pos (CohomologyRing F) n)
    (h : ∀ k a, loopCoord ω degx pos φ n k a t ∈ TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n) (w - (deg a : ℤ) - 2 * k)) :
    t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w := by
  obtain ⟨f, hf, hc⟩ := exists_loopCoord_series ω degx pos φ n t
  rw [hf, loopStageDegree_eq_span]
  exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨deg a, φ a, f a, hφ a,
    fun k => by rw [← hc]; exact h k a, rfl⟩

theorem dilaton_mem (n : ℕ) :
    ((HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : CohomologyRing F)) ∈
      loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2 := by
  rw [loopStageDegree_eq_span]
  refine Submodule.subset_span ⟨0, 1, _,
    SetLike.GradedOne.one_mem (A := DirectSum.summand ℂ (cohomologyPart F)), fun k => ?_, rfl⟩
  rw [HahnSeries.coeff_single]
  split_ifs with hk
  · subst hk
    exact one_mem_quotientPiece degΓ ω degx pos n
  · exact Submodule.zero_mem _

include hφ in
/-- A homogeneous family whose nonnegative modes at the first stage are those of the dilaton shift
has an admissible input: its nonnegative modes minus the dilaton shift. -/
theorem exists_input (y : ∀ n, LoopStage ω degx pos (CohomologyRing F) n)
    (hy : y ∈ loopDegree degΓ ω degx pos (cohomologyPart F) 2)
    (hy0 : ∀ (k : ℕ) a, loopCoord ω degx pos φ 0 (k : ℤ) a (y 0) =
      if k = 1 then algebraMap ℂ (Stage ω degx pos 0) (φ.repr 1 a) else 0) :
    ∃ t : loop degΓ ω degx pos (cohomologyPart F),
      (t ∈ loopPositive degΓ ω degx pos (cohomologyPart F) ∧
        t.1 ∈ loopDegree degΓ ω degx pos (cohomologyPart F) 2 ∧ t.1 0 = 0) ∧
      ∀ n (k : ℕ) a, loopCoord ω degx pos φ n (k : ℤ) a (t.1 n) =
        loopCoord ω degx pos φ n (k : ℤ) a (y n) -
          if k = 1 then algebraMap ℂ (Stage ω degx pos n) (φ.repr 1 a) else 0 := by
  rw [mem_loopDegree_iff] at hy
  have hdil : ∀ n (k : ℤ) a, loopCoord ω degx pos φ n k a
      ((HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : CohomologyRing F)) =
      if k = 1 then algebraMap ℂ (Stage ω degx pos n) (φ.repr 1 a) else 0 := by
    intro n k a
    rw [loopCoord_tmul, HahnSeries.coeff_single, Algebra.algebraMap_eq_smul_one]
    split_ifs
    · rfl
    · exact smul_zero _
  choose s hs using fun n => exists_nonneg_part ω degx pos φ n (y n -
    (HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : CohomologyRing F))
  simp only [map_sub, hdil] at hs
  have hsT : ∀ n, loopTransition ω degx pos (CohomologyRing F) n (s (n + 1)) = s n := by
    intro n
    refine loopCoord_ext ω degx pos φ n _ _ fun k a => ?_
    rw [loopCoord_loopTransition, hs, hs, ← hy.1 n, loopCoord_loopTransition]
    split_ifs
    · rw [map_sub, AlgHom.commutes]
    · rw [map_sub, map_zero]
    · exact map_zero _
  have hsD : ∀ n, s n ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n 2 := by
    intro n
    refine mem_loopStageDegree_of_loopCoord F degΓ ω degx pos φ deg hφ n 2 _ fun k a => ?_
    rw [hs, ← hdil]
    split_ifs
    · exact Submodule.sub_mem _
        (loopCoord_mem_quotientPiece F degΓ ω degx pos φ deg hφ n 2 _ (hy.2 n) k a)
        (loopCoord_mem_quotientPiece F degΓ ω degx pos φ deg hφ n 2 _
          (dilaton_mem F degΓ ω degx pos n) k a)
    · exact Submodule.zero_mem _
  have hsL : s ∈ loopDegree degΓ ω degx pos (cohomologyPart F) 2 :=
    (mem_loopDegree_iff degΓ ω degx pos (cohomologyPart F) _ _).mpr ⟨hsT, hsD⟩
  refine ⟨⟨s, Submodule.mem_iSup_of_mem 2 hsL⟩, ⟨?_, hsL, ?_⟩, fun n k a => ?_⟩
  · refine (mem_loopPositive_iff degΓ ω degx pos (cohomologyPart F) _).mpr fun n => ?_
    refine (mem_loopStagePositive_iff ω degx pos φ n (s n)).mpr fun k hk a => ?_
    rw [hs, ite_eq_right (not_le.mpr hk)]
  · refine loopCoord_ext ω degx pos φ 0 _ _ fun k a => ?_
    refine (hs 0 k a).trans ?_
    rw [map_zero]
    split_ifs with h h1
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [hy0 m a, ite_eq_left (by exact_mod_cast h1), sub_self]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [hy0 m a, ite_eq_right (by exact_mod_cast h1), sub_self]
    · rfl
  · refine (hs n k a).trans ?_
    rw [ite_eq_left (Int.natCast_nonneg k)]
    simp only [Nat.cast_eq_one]

end HodgeAtoms.QRR
