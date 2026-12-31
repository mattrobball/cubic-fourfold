module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

noncomputable local instance coordRing : Ring (CohomologyRing F) :=
  @DirectSum.ring ℕ _ (cohomologyPart F) _ _
    (HodgeAtoms.singularCohomologyGRing (TopCat.of (ComplexPoint F.over)) ℂ)
noncomputable local instance coordAddCommGroup : AddCommGroup (CohomologyRing F) :=
  Ring.toAddCommGroup
noncomputable local instance coordModule :
    @Module ℂ (CohomologyRing F) _ Ring.toAddCommGroup.toAddCommMonoid :=
  Algebra.toModule

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
  (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I] [DecidableEq I]
  (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
  (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))

include hφ in
/-- The coordinates of a homogeneous element of a stage are homogeneous: if `t` lies in the
degree-`w` part of a stage of the loop module, then the coefficient of `z^k` of `t`, expanded in
the basis `φ`, has component at `φ_a` in the degree-`w - deg a - 2k` piece of the stage. -/
theorem loopCoeff_repr_mem_quotientPiece (n : ℕ) (w : ℤ)
    (t : LoopStage ω degx pos (CohomologyRing F) n)
    (ht : t ∈ loopStageDegree degΓ ω degx pos (cohomologyPart F) n w)
    (k : ℤ) (a : I) :
    (φ.baseChange (Stage ω degx pos n)).repr
        (loopCoeff (H := CohomologyRing F) ω degx pos n k t) a ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece (filtration ω degx pos n)
        (w - (deg a : ℤ) - 2 * k) := by
  classical
  have hφ' : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a := fun j => by
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp (hφ j)
    exact ⟨a, ha.symm⟩
  have hsmul : ∀ (c : ℂ) (x : LoopStage ω degx pos (CohomologyRing F) n),
      (φ.baseChange (Stage ω degx pos n)).repr
        (loopCoeff (H := CohomologyRing F) ω degx pos n k (c • x)) a =
      c • (φ.baseChange (Stage ω degx pos n)).repr
        (loopCoeff (H := CohomologyRing F) ω degx pos n k x) a := by
    intro c x
    rw [(loopCoeff (H := CohomologyRing F) ω degx pos n k).map_smul]
    rw [← algebraMap_smul (Stage ω degx pos n) c]
    rw [LinearEquiv.map_smul]
    rw [Finsupp.smul_apply, algebraMap_smul]
  rw [loopStageDegree_eq_span] at ht
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨i, x, f, hx, hf, rfl⟩ := h
    rw [loopCoeff_tmul, Module.Basis.baseChange_repr_tmul]
    by_cases hi : deg a = i
    · subst hi
      exact Submodule.smul_mem _ _ (hf k)
    · have h0 : φ.repr x a = 0 := by
        obtain ⟨y, rfl⟩ := DirectSum.mem_summand.mp hx
        exact gradedBasis_repr_of_ne φ deg hφ' i y a hi
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  | zero =>
    rw [map_zero, map_zero, Finsupp.zero_apply]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [hsmul c x]
    exact Submodule.smul_mem _ c hx

end HodgeAtoms.QRR
