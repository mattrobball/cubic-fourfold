module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction

import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_weight_function
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_moves_point
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.weight_lambda_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The Borel parameter vanishes locally around a nonfixed orbit in the log-radius product. -/
@[blueprint "borel_nonfixed_local_parameter"]
theorem borelNonfixedLocalParameter
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y)
    [MulAction ℂˣ ℝ] [ContinuousSMul ℂˣ ℝ]
    (_hact : ∀ (t : ℂˣ) (r : ℝ), t • r = Real.log ‖(t : ℂ)‖ + r)
    (K : Type) [Field K] [CharZero K] :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    ∀ y : ComplexPoint Y, y ∉ MulAction.fixedPoints ℂˣ (ComplexPoint Y) →
      ∃ V : SubMulAction ℂˣ (ℝ × ComplexPoint Y), ((0 : ℝ), y) ∈ V ∧
        IsOpen (V : Set (ℝ × ComplexPoint Y)) ∧ borelLambda V K = 0 := by
  classical
  letI := a
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  haveI : CompactSpace (ComplexPoint Y) := proper_analytic_points_compact Y
  haveI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  intro y hy
  obtain ⟨s₀, hs₀, hmove⟩ := exists_unit_norm_smul_ne_of_not_fixed_point Y a y hy
  obtain ⟨m, hm, f, hf, hfy⟩ := borelCircleWeightFunction (M := ComplexPoint Y) hs₀ hmove
  obtain ⟨n, hn, g, hg, hgy⟩ : ∃ (n : ℕ), 0 < n ∧ ∃ g : C(ComplexPoint Y, ℂ),
      (∀ (s : ℂˣ), ‖(s : ℂ)‖ = 1 → ∀ x, g (s • x) = (s : ℂ) ^ n * g x) ∧ g y ≠ 0 := by
    rcases hm.lt_or_gt with hneg | hpos
    · refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ⟨fun x => starRingEnd ℂ (f x), ?_⟩, ?_, ?_⟩
      · exact Complex.continuous_conj.comp f.continuous
      · intro s hs x
        have hconj : starRingEnd ℂ (s : ℂ) = ((s⁻¹ : ℂˣ) : ℂ) := by
          rw [Units.val_inv_eq_inv_val]
          apply eq_inv_of_mul_eq_one_left
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]
          norm_num
        show starRingEnd ℂ (f (s • x)) = (s : ℂ) ^ m.natAbs * starRingEnd ℂ (f x)
        rw [hf s hs x, ← zpow_natCast, Int.ofNat_natAbs_of_nonpos hneg.le]
        simp only [map_mul, map_zpow₀, hconj, ← Units.val_zpow_eq_zpow_val, inv_zpow',
          Units.val_zpow_eq_zpow_val]
        congr 1
        have h := congrArg (fun u : ℂˣ => (u : ℂ)) (inv_zpow' s m)
        simpa only [Units.val_zpow_eq_zpow_val] using h
      · exact fun h => hfy (by simpa using congrArg (starRingEnd ℂ) h)
    · refine ⟨m.toNat, by omega, f, ?_, hfy⟩
      intro s hs x
      rw [hf s hs x, ← zpow_natCast, Int.toNat_of_nonneg hpos.le]
  let rad : ℝ → ℂˣ := fun r => ⟨(Real.exp (-r) : ℂ), (Real.exp r : ℂ), by
    simp only [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one], by
    simp only [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]⟩
  have hrad_val : ∀ r : ℝ, (rad r : ℂ) = (Real.exp (-r) : ℂ) := fun _ => rfl
  have hrad_cont : Continuous rad := by
    rw [Units.continuous_iff]
    constructor
    · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
    · exact Complex.continuous_ofReal.comp Real.continuous_exp
  let F : ℝ × ComplexPoint Y → ℂ :=
    fun p => (Real.exp ((n : ℝ) * p.1) : ℂ) * g (rad p.1 • p.2)
  have hF_cont : Continuous F := by
    apply Continuous.mul
    · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))
    · exact g.continuous.comp ((hrad_cont.comp continuous_fst).smul continuous_snd)
  have hF_equiv : ∀ (t : ℂˣ) (p : ℝ × ComplexPoint Y), F (t • p) = (t : ℂ) ^ n * F p := by
    intro t p
    have htpos : 0 < ‖(t : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero t)
    have htne : ((‖(t : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr htpos.ne'
    let u : ℂˣ := Units.mk0 ((t : ℂ) / ((‖(t : ℂ)‖ : ℝ) : ℂ))
      (div_ne_zero (Units.ne_zero t) htne)
    have hu_val : (u : ℂ) = (t : ℂ) / ((‖(t : ℂ)‖ : ℝ) : ℂ) := rfl
    have hu_norm : ‖(u : ℂ)‖ = 1 := by
      rw [hu_val, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self htpos.ne'
    have hexp : (Real.exp (-(Real.log ‖(t : ℂ)‖ + p.1)) : ℂ) =
        ((‖(t : ℂ)‖ : ℝ) : ℂ)⁻¹ * (Real.exp (-p.1) : ℂ) := by
      have hreal : Real.exp (-(Real.log ‖(t : ℂ)‖ + p.1)) =
          ‖(t : ℂ)‖⁻¹ * Real.exp (-p.1) := by
        rw [show -(Real.log ‖(t : ℂ)‖ + p.1) = -Real.log ‖(t : ℂ)‖ + -p.1 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log htpos]
      rw [hreal]
      push_cast
      ring
    have hprod : rad (t • p.1) * t = u * rad p.1 := by
      have ht0 : (t : ℂ) ≠ 0 := Units.ne_zero t
      apply Units.ext
      simp only [Units.val_mul, hrad_val, hu_val, _hact t p.1, hexp]
      field_simp
    have hexpfac : (Real.exp ((n : ℝ) * (Real.log ‖(t : ℂ)‖ + p.1)) : ℂ) =
        ((‖(t : ℂ)‖ : ℝ) : ℂ) ^ n * (Real.exp ((n : ℝ) * p.1) : ℂ) := by
      have hreal : Real.exp ((n : ℝ) * (Real.log ‖(t : ℂ)‖ + p.1)) =
          ‖(t : ℂ)‖ ^ n * Real.exp ((n : ℝ) * p.1) := by
        rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log htpos]
      rw [hreal]
      push_cast
      ring
    have htn : ((‖(t : ℂ)‖ : ℝ) : ℂ) ^ n * ((t : ℂ) / ((‖(t : ℂ)‖ : ℝ) : ℂ)) ^ n =
        (t : ℂ) ^ n := by
      rw [← mul_pow]
      congr 1
      rw [mul_comm, div_mul_cancel₀ _ htne]
    have hsmul : rad (t • p.1) • (t • p.2) = u • (rad p.1 • p.2) := by
      calc rad (t • p.1) • (t • p.2) = (rad (t • p.1) * t) • p.2 := (mul_smul _ _ _).symm
        _ = (u * rad p.1) • p.2 := by rw [hprod]
        _ = u • (rad p.1 • p.2) := mul_smul _ _ _
    show (Real.exp ((n : ℝ) * (t • p.1)) : ℂ) * g (rad (t • p.1) • (t • p.2)) =
      (t : ℂ) ^ n * ((Real.exp ((n : ℝ) * p.1) : ℂ) * g (rad p.1 • p.2))
    rw [hsmul, _hact t p.1, hexpfac, hg u hu_norm, hu_val, ← htn]
    ring
  let V0 : SubMulAction ℂˣ (ℝ × ComplexPoint Y) :=
    { carrier := {p | F p ≠ 0}
      smul_mem' := by
        intro t p hp
        show F (t • p) ≠ 0
        rw [hF_equiv]
        exact mul_ne_zero (pow_ne_zero n (Units.ne_zero t)) hp }
  refine ⟨V0, ?_, ?_, ?_⟩
  · show F ((0 : ℝ), y) ≠ 0
    have hrad0 : rad 0 = 1 := by
      apply Units.ext
      simp only [hrad_val, Units.val_one]
      simp
    show (Real.exp ((n : ℝ) * 0) : ℂ) * g (rad 0 • y) ≠ 0
    rw [hrad0]
    simpa using hgy
  · have hset : (V0 : Set (ℝ × ComplexPoint Y)) = F ⁻¹' {0}ᶜ := rfl
    rw [hset]
    exact isOpen_compl_singleton.preimage hF_cont
  · exact borelLambda_eq_zero_of_pow_weight hn
      (⟨fun v : ↥V0 => F v.val, hF_cont.comp continuous_subtypeVal⟩ : C(↥V0, ℂ))
      (fun v => v.property) (fun t v => hF_equiv t v.val) K

end HodgeAtoms
