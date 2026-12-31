module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_curve_injectivity
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fibre.api
import HodgeAtoms.Nodes.def.iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_determinacy.pairing_pushforward_congr
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Fin.VecNotation
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public noncomputable section


open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Numerical curve classes of a fibre of a Seidel variety inject into those of the variety. -/
@[blueprint "HodgeAtoms.seidelFibre_pushforward_injective"]
theorem seidelFibre_pushforward_injective (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (v : SeidelVector) (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelMk k v y)) [IsClosedImmersion j.left] :
    Function.Injective (numericalInclusionPushforward j.left (Over.w j)) := by
  -- A weight-`k` equivariant map of punctured vector spaces, for the classifying map.
  have hφex : ∃ φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)),
      ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val := by
    by_cases hk : 0 ≤ k
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
      let F : SeidelVector → (Fin (2 + 1) → ℂ) := fun v => ![v.val 0 ^ m, v.val 1 ^ m, 0]
      have hFne : ∀ v : SeidelVector, F v ≠ 0 := by
        intro v hv
        by_cases hm0 : m = 0
        · subst hm0
          have h0 := congrFun hv 0
          simp only [F, Matrix.cons_val_zero, pow_zero] at h0
          exact one_ne_zero h0
        · have h0 := congrFun hv 0
          have h1 := congrFun hv 1
          simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
          have e0 : v.val 0 = 0 := (pow_eq_zero_iff hm0).mp h0
          have e1 : v.val 1 = 0 := (pow_eq_zero_iff hm0).mp h1
          exact v.property (funext fun i => by fin_cases i <;> simp [e0, e1])
      have hFcont : Continuous F := by
        apply continuous_pi
        intro i
        fin_cases i
        · simp only [F, Matrix.cons_val_zero]
          exact ((continuous_apply 0).comp continuous_subtypeVal).pow m
        · simp only [F, Matrix.cons_val_one, Matrix.head_cons]
          exact ((continuous_apply 1).comp continuous_subtypeVal).pow m
        · simp only [F, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          exact continuous_const
      refine ⟨⟨fun v => ⟨F v, hFne v⟩, Continuous.subtype_mk hFcont _⟩, ?_⟩
      intro s v
      have hcoord : ∀ i : Fin 2, (s • v).val i = (s : ℂ) * v.val i := fun i => rfl
      funext i
      fin_cases i
      · simp only [ContinuousMap.coe_mk, F, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
          hcoord, hm, zpow_natCast, Units.val_pow_eq_pow_val]
        exact mul_pow _ _ _
      · simp only [ContinuousMap.coe_mk, F, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply,
          smul_eq_mul, hcoord, hm, zpow_natCast, Units.val_pow_eq_pow_val]
        exact mul_pow _ _ _
      · show (0 : ℂ) = ((s ^ k : ℂˣ) : ℂ) * 0
        exact (mul_zero _).symm
    · obtain ⟨m, hm, hmpos⟩ : ∃ m : ℕ, k = -(m : ℤ) ∧ 0 < m :=
        ⟨(-k).toNat, by omega, by omega⟩
      let q : SeidelVector → ℂ := fun v =>
        v.val 0 * (starRingEnd ℂ) (v.val 0) + v.val 1 * (starRingEnd ℂ) (v.val 1)
      have hqne : ∀ v : SeidelVector, q v ≠ 0 := by
        intro v hv
        have hqs : q v = ((Complex.normSq (v.val 0) + Complex.normSq (v.val 1) : ℝ) : ℂ) := by
          simp only [q, Complex.mul_conj, ← Complex.ofReal_add]
        rw [hqs] at hv
        have hsum : Complex.normSq (v.val 0) + Complex.normSq (v.val 1) = 0 := by
          exact_mod_cast hv
        have e0 : v.val 0 = 0 := by
          have h0 : Complex.normSq (v.val 0) = 0 := by
            have ha := Complex.normSq_nonneg (v.val 0)
            have hb := Complex.normSq_nonneg (v.val 1)
            linarith
          exact Complex.normSq_eq_zero.mp h0
        have e1 : v.val 1 = 0 := by
          have h1 : Complex.normSq (v.val 1) = 0 := by
            have ha := Complex.normSq_nonneg (v.val 0)
            have hb := Complex.normSq_nonneg (v.val 1)
            linarith
          exact Complex.normSq_eq_zero.mp h1
        exact v.property (funext fun i => by fin_cases i <;> simp [e0, e1])
      let F : SeidelVector → (Fin (2 + 1) → ℂ) := fun v i =>
        ((q v) ^ m)⁻¹ * ![((starRingEnd ℂ) (v.val 0)) ^ m, ((starRingEnd ℂ) (v.val 1)) ^ m, 0] i
      have hFne : ∀ v : SeidelVector, F v ≠ 0 := by
        intro v hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
        have hne : ((q v) ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m (hqne v))
        have hc0 : (starRingEnd ℂ) (v.val 0) = 0 :=
          (pow_eq_zero_iff (Nat.ne_of_gt hmpos)).mp ((mul_eq_zero.mp h0).resolve_left hne)
        have hc1 : (starRingEnd ℂ) (v.val 1) = 0 :=
          (pow_eq_zero_iff (Nat.ne_of_gt hmpos)).mp ((mul_eq_zero.mp h1).resolve_left hne)
        have e0 : v.val 0 = 0 := by simpa using hc0
        have e1 : v.val 1 = 0 := by simpa using hc1
        exact v.property (funext fun i => by fin_cases i <;> simp [e0, e1])
      have hqcont : Continuous q := by
        show Continuous fun v : SeidelVector =>
          v.val 0 * (starRingEnd ℂ) (v.val 0) + v.val 1 * (starRingEnd ℂ) (v.val 1)
        apply Continuous.add
        · exact ((continuous_apply 0).comp continuous_subtypeVal).mul
            (Complex.continuous_conj.comp ((continuous_apply 0).comp continuous_subtypeVal))
        · exact ((continuous_apply 1).comp continuous_subtypeVal).mul
            (Complex.continuous_conj.comp ((continuous_apply 1).comp continuous_subtypeVal))
      have hFcont : Continuous F := by
        apply continuous_pi
        intro i
        fin_cases i
        · simp only [F, Matrix.cons_val_zero]
          exact ((hqcont.pow m).inv₀ (fun v => pow_ne_zero m (hqne v))).mul
            ((Complex.continuous_conj.comp ((continuous_apply 0).comp continuous_subtypeVal)).pow m)
        · simp only [F, Matrix.cons_val_one, Matrix.head_cons]
          exact ((hqcont.pow m).inv₀ (fun v => pow_ne_zero m (hqne v))).mul
            ((Complex.continuous_conj.comp ((continuous_apply 1).comp continuous_subtypeVal)).pow m)
        · show Continuous fun v : SeidelVector => ((q v) ^ m)⁻¹ * (0 : ℂ)
          simp only [mul_zero]
          exact continuous_const
      refine ⟨⟨fun v => ⟨F v, hFne v⟩, Continuous.subtype_mk hFcont _⟩, ?_⟩
      intro s v
      have hcoord : ∀ i : Fin 2, (s • v).val i = (s : ℂ) * v.val i := fun i => rfl
      have hqsmul : q (s • v) = ((s : ℂ) * (starRingEnd ℂ) (s : ℂ)) * q v := by
        simp only [q, hcoord, map_mul]
        ring
      have hs0 : (s : ℂ) ≠ 0 := Units.ne_zero s
      have hcs : (starRingEnd ℂ) (s : ℂ) ≠ 0 := by
        intro h
        apply hs0
        have h2 := congrArg (starRingEnd ℂ) h
        simpa using h2
      have hq0 : q v ≠ 0 := hqne v
      funext i
      fin_cases i
      · show ((q (s • v)) ^ m)⁻¹ * ((starRingEnd ℂ) ((s : ℂ) * v.val 0)) ^ m =
          ((s ^ k : ℂˣ) : ℂ) * (((q v) ^ m)⁻¹ * ((starRingEnd ℂ) (v.val 0)) ^ m)
        rw [hqsmul, map_mul, hm]
        simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          mul_pow, mul_inv]
        field_simp [pow_ne_zero m hs0, pow_ne_zero m hcs, pow_ne_zero m hq0]
      · show ((q (s • v)) ^ m)⁻¹ * ((starRingEnd ℂ) ((s : ℂ) * v.val 1)) ^ m =
          ((s ^ k : ℂˣ) : ℂ) * (((q v) ^ m)⁻¹ * ((starRingEnd ℂ) (v.val 1)) ^ m)
        rw [hqsmul, map_mul, hm]
        simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          mul_pow, mul_inv]
        field_simp [pow_ne_zero m hs0, pow_ne_zero m hcs, pow_ne_zero m hq0]
      · show (((q (s • v)) ^ m)⁻¹ * (0 : ℂ)) =
          ((s ^ k : ℂˣ) : ℂ) * (((q v) ^ m)⁻¹ * (0 : ℂ))
        simp
  obtain ⟨φ, hφ⟩ := hφex
  -- The Borel parameter is regular on Y, by equivariant formality.
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨N, b, d, -, hd⟩ := borelHomogeneousBasis_of_algebraic_action Y action
  have hXmz (v : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
      (Polynomial.X : Polynomial ℂ) • v = borelLambda (ComplexPoint Y.over) ℂ * v := by
    change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) Polynomial.X * v = _
    rw [Polynomial.aeval_X]
  have hinj : Function.Injective (fun v : BorelCohomologyRing (ComplexPoint Y.over) ℂ =>
      borelLambda (ComplexPoint Y.over) ℂ * v) := by
    intro v w hvw
    have h : (Polynomial.X : Polynomial ℂ) • v = (Polynomial.X : Polynomial ℂ) • w :=
      (hXmz v).trans (hvw.trans (hXmz w).symm)
    apply b.repr.injective
    ext1 j
    have hj := congrArg (fun z => b.repr z j) h
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hj
    exact mul_left_cancel₀ Polynomial.X_ne_zero hj
  -- Restriction to the fibre over zero is surjective on H^2.
  let j0C : C(ComplexPoint Y.over, ComplexPoint E.variety.over) :=
    ⟨fun y => E.points (seidelFibreZero k (ComplexPoint Y.over) y),
     E.points.continuous.comp (seidelFibreZero k (ComplexPoint Y.over)).continuous⟩
  have hsurj0 : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom j0C) 2).hom := by
    intro a
    obtain ⟨eta, heta⟩ := borelStageRes_surjective_of_lambda_injective
      (ComplexPoint Y.over) hinj 2 a
    rw [borelStageRes_apply] at heta
    refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (E.toBorel φ hφ) 2).hom eta, ?_⟩
    have hfb := SeidelVariety.toBorel_fibre_pullback E φ hφ (TopCat.ofHom j0C) (fun y => rfl)
    have step1 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom j0C ≫ E.toBorel φ hφ) 2).hom eta =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom j0C) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (E.toBorel φ hφ) 2).hom eta) :=
      DFunLike.congr_fun (congrArg (fun F => F.hom)
        (TopCat.singularCohomologyMap_comp (TopCat.ofHom j0C) (E.toBorel φ hφ) 2)) eta
    rw [← step1, hfb]
    exact heta
  -- The given fibre is homotopic to the fibre over zero.
  let fvC : C(ComplexPoint Y.over, ComplexPoint E.variety.over) :=
    ⟨fun y => E.points (seidelMk k v y),
     E.points.continuous.comp
       (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id))⟩
  have hfv : ∀ y, fvC y = Point.map j y := fun y => (hj y).symm
  have hr : 1 < Module.rank ℝ (Fin 2 → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    norm_num [Complex.finrank_real_complex]
  have hpc : PathConnectedSpace SeidelVector :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank hr 0)
  obtain ⟨path⟩ := PathConnectedSpace.joined v seidelZeroVector
  have hhom : ContinuousMap.Homotopy fvC j0C := by
    refine ⟨⟨fun p => E.points (seidelMk k (path p.1) p.2), ?_⟩, ?_, ?_⟩
    · exact E.points.continuous.comp (continuous_quotient_mk'.comp
        ((path.continuous.comp continuous_fst).prodMk continuous_snd))
    · intro y
      show E.points (seidelMk k (path 0) y) = E.points (seidelMk k v y)
      rw [path.source]
    · intro y
      show E.points (seidelMk k (path 1) y) =
        E.points (seidelFibreZero k (ComplexPoint Y.over) y)
      rw [path.target, seidelFibreZero_apply]
  apply effectiveInclusion_injective_of_surjective j
  intro a
  obtain ⟨xi, hxi⟩ := hsurj0 a
  refine ⟨xi, ?_⟩
  rw [singularCohomologyMap_complexAnalytification]
  have hfveq : Point.continuousMap j = fvC := ContinuousMap.ext fun y => (hfv y).symm
  rw [hfveq]
  have hceq : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom fvC) 2 =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom j0C) 2 :=
    TopCat.Homotopy.congr_singularCohomologyMap hhom (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2
  rw [hceq]
  exact hxi

end HodgeAtoms
