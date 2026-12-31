module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import Mathlib.LinearAlgebra.Basis.SMul
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

/-- A homogeneous basis contains a scalar multiple of the unit. Only that
one basis vector needs to change to obtain a frame for the ordinary cone. -/
theorem exists_unit_rescaling (Z : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] (φ : Module.Basis I ℂ (CohomologyRing Z))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg i)) :
    ∃ (w : I → ℂˣ) (u : I), deg u = 0 ∧ φ.unitsSMul w u = 1 ∧
      (∀ i, i ≠ u → w i = 1) ∧
      ∀ i, φ.unitsSMul w i ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg i) := by
  classical
  let T := TopCat.of (ComplexPoint Z.over)
  let : PathConnectedSpace T := BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral Z.over
  obtain ⟨x⟩ := (inferInstance : Nonempty T)
  let π := DirectSum.component ℂ ℕ (cohomologyPart Z) 0
  have hu : π (1 : CohomologyRing Z) = TopCat.singularCohomologyZeroOne (k := ℂ) T := by
    rw [one_ordinaryCohomologyRing]
    exact DirectSum.component.lof_self (M := cohomologyPart Z) ℂ 0 _
  obtain ⟨u, hdeg⟩ : ∃ i, deg i = 0 := by
    by_contra! h
    have hz : π (1 : CohomologyRing Z) = 0 := by
      rw [← φ.sum_repr 1, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp (hφ i)
      rw [map_smul, ← ha]
      change _ • π (DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) a) = 0
      dsimp only [π]
      rw [DirectSum.component.of, dite_eq_right (h i), smul_zero]
    rw [hu] at hz
    have he := congrArg (TauCeti.singularCohomologyZeroEval x) hz
    simp at he
  have hm := hφ u
  rw [hdeg] at hm
  obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hm
  let c : ℂ := TauCeti.singularCohomologyZeroEval x a
  have hc : φ u = c • (1 : CohomologyRing Z) := by
    rw [← ha, one_ordinaryCohomologyRing]
    change DirectSum.lof ℂ ℕ (cohomologyPart Z) 0 a = c • DirectSum.lof ℂ ℕ (cohomologyPart Z) 0 _
    rw [← map_smul]
    exact congrArg _ (TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x a)
  have hn : c ≠ 0 := fun h => φ.ne_zero u (by rw [hc, h, zero_smul])
  let w := fun i => if i = u then (Units.mk0 c hn)⁻¹ else (1 : ℂˣ)
  refine ⟨w, u, hdeg, ?_, fun i hi => ite_eq_right hi, fun i => ?_⟩
  · rw [Module.Basis.unitsSMul_apply, Units.smul_def, hc]
    simp [w, smul_smul, hn]
  · rw [Module.Basis.unitsSMul_apply, Units.smul_def]
    exact Submodule.smul_mem _ _ (hφ i)

/-- A change of frame by a permutation and units acts contragrediently on each loop coordinate. -/
theorem loopCoord_rescale {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (wt : J → ℤ) (pos : J → ℕ)
    {H : Type} [Ring H] [Algebra ℂ H] {I K : Type} (φ : Module.Basis I ℂ H)
    (w : I → ℂˣ) (e : I ≃ K) (n : ℕ) (p : ℤ) (b : K) (z : LoopStage ω wt pos H n) :
    loopCoord ω wt pos ((φ.unitsSMul w).reindex e) n p b z =
      (↑((w (e.symm b))⁻¹) : ℂ) • loopCoord ω wt pos φ n p (e.symm b) z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | tmul f x =>
    rw [loopCoord_tmul, loopCoord_tmul, Module.Basis.repr_reindex,
      Finsupp.equivMapDomain_apply, Module.Basis.repr_unitsSMul, Units.smul_def,
      smul_eq_mul, mul_smul]

end HodgeAtoms.QRR
