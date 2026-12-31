module

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.unstable_primary
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product

/-!
# Properties of the flow twist of the normalized inverse Euler correlators

This file proves the properties of `qrrFlowTwistedCorrelator`: the evaluation at the flow
parameter `u = 1` recovers the twisted correlators, the evaluation at `u = 0` recovers the
untwisted (empty-twist) correlators, the vanishing bound for the total psi power, and the
vanishing for insertions of odd total cohomological degree. The remaining properties of
qrr_correlator_flow (supersymmetry, unstable values, degree-zero three-point value, and the
Grothendieck-Riemann-Roch derivative) are not proved here.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
  TauCeti.AlgebraicGeometry
open scoped BigOperators DirectSum TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Stack
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

variable {Y : SmoothProjectiveComplexVariety}

/-! ### The constant term of the flow series -/

/-- The constant term of the flow series `s_α` vanishes. -/
theorem flowTwistSeries_constantCoeff (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) (α : W) :
    PowerSeries.constantCoeff (Stack.flowTwistSeries n β W V α) = 0 := by
  rw [Stack.flowTwistSeries, PowerSeries.constantCoeff_mk]
  simp

/-- The substituted flow series `U · map C s_α` has vanishing constant term. -/
theorem flowTwistSFlow_constantCoeff (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) (α : W) :
    PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
        PowerSeries.map (Polynomial.C :
          Stack.flowTwistAlgebra n β W V →+* Polynomial (Stack.flowTwistAlgebra n β W V))
          (Stack.flowTwistSeries n β W V α)) = 0 := by
  have hs := flowTwistSeries_constantCoeff n β W V α
  have hcm : PowerSeries.constantCoeff (PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
        Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)) = 0 := by
    have h : PowerSeries.constantCoeff (PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
        Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))
        = Polynomial.C (PowerSeries.constantCoeff (Stack.flowTwistSeries n β W V α)) := rfl
    rw [h, hs, map_zero]
  rw [map_mul, PowerSeries.constantCoeff_C, hcm, mul_zero]

/-! ### Evaluation at the flow parameter `u = 1` -/

/-- The `u = 1` evaluation of the full flow-twist series is the product of the exponential
substitutions of the untwisted series, in `A_F`. -/
theorem map_flowTwistTFlow_evalOne (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    PowerSeries.map (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))
      (Stack.flowTwistTFlow n β W V) =
      ∏ α : W, (PowerSeries.exp (Stack.flowTwistAlgebra n β W V)).subst
        (Stack.flowTwistSeries n β W V α) := by
  rw [Stack.flowTwistTFlow, map_prod]
  apply Finset.prod_congr rfl
  intro α _
  have hcomp : (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V)).comp
      (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
        Polynomial (Stack.flowTwistAlgebra n β W V)) =
      RingHom.id (Stack.flowTwistAlgebra n β W V) := by
    ext x
    simp [Polynomial.coe_evalRingHom]
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
        PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
          Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (flowTwistSFlow_constantCoeff n β W V α)
  have hs : MvPowerSeries.map (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))
      (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
        PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
          Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)) =
        Stack.flowTwistSeries n β W V α :=
    show PowerSeries.map (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))
        (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
          PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)) =
        Stack.flowTwistSeries n β W V α from by
      have hmm : ∀ x : PowerSeries (Stack.flowTwistAlgebra n β W V),
          PowerSeries.map (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))
            (PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
              Polynomial (Stack.flowTwistAlgebra n β W V)) x)
          = PowerSeries.map ((Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V)).comp
              (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
                Polynomial (Stack.flowTwistAlgebra n β W V))) x :=
        fun x => (DFunLike.congr_fun (PowerSeries.map_comp (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
          Polynomial (Stack.flowTwistAlgebra n β W V)) (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))) x).symm
      rw [map_mul, PowerSeries.map_C, hmm, hcomp, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        show PowerSeries.C (1 : Stack.flowTwistAlgebra n β W V) = 1 from map_one _, one_mul]
      exact congrFun PowerSeries.map_id _
  rw [show PowerSeries.map (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))
        ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
          (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
            PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
              Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))) =
      MvPowerSeries.map (Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V))
        ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
          (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
            PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
              Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))) from rfl,
    PowerSeries.map_subst hsub (PowerSeries.exp _), PowerSeries.map_exp, hs]

/-- Exponential substitution with the flow series is independent of whether `exp` is taken over
`ℚ` or over `A_F`. -/
theorem expℚ_subst_eq_exp_subst (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) (α : W) :
    (PowerSeries.exp ℚ).subst (Stack.flowTwistSeries n β W V α) =
      (PowerSeries.exp (Stack.flowTwistAlgebra n β W V)).subst
        (Stack.flowTwistSeries n β W V α) := by
  have hsub : PowerSeries.HasSubst (Stack.flowTwistSeries n β W V α) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (flowTwistSeries_constantCoeff n β W V α)
  apply PowerSeries.ext
  intro e
  rw [PowerSeries.coeff_subst' hsub, PowerSeries.coeff_subst' hsub]
  apply finsum_congr
  intro d
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp, Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- The coefficient of the flow-twist total operation at `u = 1` is the coefficient of the
exponential product, computed over `ℚ` in the original twist operation. -/
theorem coeff_flowTwistTwistingOperationTotal_evalOne (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) :
    Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V)
        (Stack.qrrFlowTwistingOperationTotal n β W hW V j) =
      PowerSeries.coeff j (∏ α : W, (PowerSeries.exp ℚ).subst
        (Stack.flowTwistSeries n β W V α)) := by
  rw [Stack.qrrFlowTwistingOperationTotal, ← PowerSeries.coeff_map, map_flowTwistTFlow_evalOne n β W V]
  apply congrArg (PowerSeries.coeff j)
  apply Finset.prod_congr rfl
  intro α _
  exact (expℚ_subst_eq_exp_subst n β W V α).symm

/-! ### Evaluation at the flow parameter `u = 0` -/

/-- The `u = 0` evaluation of the full flow-twist series is `1`. -/
theorem map_flowTwistTFlow_evalZero (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    PowerSeries.map (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
      (Stack.flowTwistTFlow n β W V) = 1 := by
  rw [Stack.flowTwistTFlow, map_prod]
  have hα : ∀ α : W, PowerSeries.map
      (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
      ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
        (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
          PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))) = 1 := by
    intro α
    have hsub : PowerSeries.HasSubst
        (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
          PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (flowTwistSFlow_constantCoeff n β W V α)
    have hcomp0 : (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V)).comp
        (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
          Polynomial (Stack.flowTwistAlgebra n β W V)) =
        RingHom.id (Stack.flowTwistAlgebra n β W V) := by
      ext x
      simp [Polynomial.coe_evalRingHom]
    have h0 : MvPowerSeries.map (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
        (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
          PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V))
            (Stack.flowTwistSeries n β W V α)) = 0 :=
      show PowerSeries.map (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
          (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
            PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
              Polynomial (Stack.flowTwistAlgebra n β W V))
              (Stack.flowTwistSeries n β W V α)) = 0 from by
        have hmm₀ : ∀ x : PowerSeries (Stack.flowTwistAlgebra n β W V),
            PowerSeries.map (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
              (PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
                Polynomial (Stack.flowTwistAlgebra n β W V)) x)
            = PowerSeries.map ((Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V)).comp
                (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
                  Polynomial (Stack.flowTwistAlgebra n β W V))) x :=
          fun x => (DFunLike.congr_fun (PowerSeries.map_comp (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V)) (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))) x).symm
        rw [map_mul, PowerSeries.map_C, hmm₀, hcomp0, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, show PowerSeries.C (0 : Stack.flowTwistAlgebra n β W V) = 0 from
            map_zero _, zero_mul]
    rw [show PowerSeries.map (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
          ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
            (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
              PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
                Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))) =
        MvPowerSeries.map (Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V))
          ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
            (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
              PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
                Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)))
        from rfl,
      PowerSeries.map_subst hsub (PowerSeries.exp _), PowerSeries.map_exp, h0,
      PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp,
      Algebra.algebraMap_self, MvPowerSeries.map_id]
    exact map_one _
  rw [Finset.prod_congr rfl fun α _ => hα α]
  exact Finset.prod_const_one

/-- The coefficient of the flow-twist total operation at `u = 0` vanishes except in degree
`j = 0`, where it is `1`. -/
theorem coeff_flowTwistTwistingOperationTotal_evalZero (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) :
    Polynomial.evalRingHom (0 : Stack.flowTwistAlgebra n β W V)
        (Stack.qrrFlowTwistingOperationTotal n β W hW V j) =
      if j = 0 then 1 else 0 := by
  rw [Stack.qrrFlowTwistingOperationTotal, ← PowerSeries.coeff_map, map_flowTwistTFlow_evalZero n β W V]
  exact PowerSeries.coeff_one j

/-! ### The flow operations sum to the original twisting operation -/

/-- The sum of the `r`-indexed flow operations of degree `j` is the original twisting operation
of degree `j` (the `u = 1` evaluation of the flow total operation). -/
theorem qrrFlowTwistingOperation_sum (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) (m : ℤ)
    (x : rationalChowGroup (Stack.stableMapDMRealization Y n β).X m) :
    ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
      Stack.qrrFlowTwistingOperation n β W hW V j r m x =
        Stack.qrrTwistingOperation n β W hW V j m x := by
  classical
  have hsumSup : ∀ p : Polynomial (Stack.flowTwistAlgebra n β W V),
      ∑ r ∈ p.support, p.coeff r = Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V) p := by
    intro p
    have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := by
      intro r hr
      rw [Finset.mem_range]
      by_contra hlt
      exact (Polynomial.mem_support_iff.mp hr)
        (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    have hz : ∀ r ∈ Finset.range (p.natDegree + 1), r ∉ p.support → p.coeff r = 0 := by
      intro r _ hr
      by_contra hne
      exact hr (Polynomial.mem_support_iff.mpr hne)
    rw [show Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V) p
          = Polynomial.eval 1 p from rfl,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) 1,
      Finset.sum_subset hsub hz]
    refine Finset.sum_congr rfl fun r _ => by simp
  have hcoeSum : ∀ (s : Finset ℕ) (f : ℕ → Stack.flowTwistAlgebra n β W V),
      (∑ i ∈ s, ((f i : Stack.flowTwistAlgebra n β W V) :
          Module.End ℚ (DirectSum ℤ fun m' =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X m')))
        = ((∑ i ∈ s, f i : Stack.flowTwistAlgebra n β W V) :
          Module.End ℚ (DirectSum ℤ fun m' =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X m')) := by
    intro s f
    let coeLin : Stack.flowTwistAlgebra n β W V →+
        Module.End ℚ (DirectSum ℤ fun m' =>
          rationalChowGroup (Stack.stableMapDMRealization Y n β).X m') :=
      { toFun := fun x => (x : Module.End ℚ (DirectSum ℤ fun m' =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X m'))
        map_add' := fun x y => rfl
        map_zero' := rfl }
    have h := map_sum coeLin f s
    exact (h.trans (Finset.sum_congr rfl fun i _ => rfl)).symm
  have key : ∀ (p : Polynomial (Stack.flowTwistAlgebra n β W V))
      (y : DirectSum ℤ fun m' => rationalChowGroup (Stack.stableMapDMRealization Y n β).X m'),
      ∑ r ∈ p.support, (DirectSum.component ℚ ℤ
          (fun d => rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) (m - (j : ℤ)))
        (((p.coeff r : Stack.flowTwistAlgebra n β W V) :
          Module.End ℚ (DirectSum ℤ fun m' =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X m')) y)
      = (DirectSum.component ℚ ℤ (fun d =>
          rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) (m - (j : ℤ)))
        (((Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V) p :
            Stack.flowTwistAlgebra n β W V) :
          Module.End ℚ (DirectSum ℤ fun m' =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X m')) y) := by
    intro p y
    rw [← map_sum]
    rw [← LinearMap.sum_apply]
    rw [← hsumSup p, hcoeSum]
  calc ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
        Stack.qrrFlowTwistingOperation n β W hW V j r m x
      = ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
          (DirectSum.component ℚ ℤ (fun d =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) (m - (j : ℤ)))
            ((((Stack.qrrFlowTwistingOperationTotal n β W hW V j).coeff r :
              Stack.flowTwistAlgebra n β W V) :
              Module.End ℚ (DirectSum ℤ fun m' =>
                rationalChowGroup (Stack.stableMapDMRealization Y n β).X m'))
            (DirectSum.lof ℚ ℤ (fun d =>
              rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) m x)) :=
        Finset.sum_congr rfl fun r _ => rfl
    _ = (DirectSum.component ℚ ℤ (fun d =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) (m - (j : ℤ)))
          (((Polynomial.evalRingHom (1 : Stack.flowTwistAlgebra n β W V)
            (Stack.qrrFlowTwistingOperationTotal n β W hW V j) :
            Stack.flowTwistAlgebra n β W V) :
            Module.End ℚ (DirectSum ℤ fun m' =>
              rationalChowGroup (Stack.stableMapDMRealization Y n β).X m'))
          (DirectSum.lof ℚ ℤ (fun d =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) m x)) :=
        key _ _
    _ = (DirectSum.component ℚ ℤ (fun d =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) (m - (j : ℤ)))
          (((PowerSeries.coeff j (∏ α : W, (PowerSeries.exp ℚ).subst
            (Stack.flowTwistSeries n β W V α)) : Stack.flowTwistAlgebra n β W V) :
            Module.End ℚ (DirectSum ℤ fun m' =>
              rationalChowGroup (Stack.stableMapDMRealization Y n β).X m'))
          (DirectSum.lof ℚ ℤ (fun d =>
            rationalChowGroup (Stack.stableMapDMRealization Y n β).X d) m x)) := by
        rw [coeff_flowTwistTwistingOperationTotal_evalOne n β W hW V j]
    _ = Stack.qrrTwistingOperation n β W hW V j m x := rfl

/-! ### The flow monomial and its evaluations -/

/-- Evaluating the flow monomial `u^r X^j c` at a polynomial `x` gives `x^r · X^j c`. -/
theorem flowMono_eval (j r : ℕ) (c : ℂ) (x : Polynomial ℂ) :
    Polynomial.eval x ((LinearMap.restrictScalars ℂ
        (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
      (Polynomial.monomial j) c) = Polynomial.monomial j c * x ^ r := by
  show Polynomial.eval x (Polynomial.monomial r (Polynomial.monomial j c)) = _
  rw [Polynomial.eval_monomial]

/-- Evaluating the flow monomial at `u = 1` recovers the inner monomial. -/
theorem flowMono_eval_one (j r : ℕ) (c : ℂ) :
    Polynomial.eval 1 ((LinearMap.restrictScalars ℂ
        (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
      (Polynomial.monomial j) c) = Polynomial.monomial j c := by
  rw [flowMono_eval]; simp

/-- Evaluating the flow monomial at `u = 0` keeps only the `u^0` term. -/
theorem flowMono_eval_zero (j r : ℕ) (c : ℂ) :
    Polynomial.eval 0 ((LinearMap.restrictScalars ℂ
        (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
      (Polynomial.monomial j) c) = if r = 0 then Polynomial.monomial j c else 0 := by
  rw [flowMono_eval]
  by_cases hr : r = 0
  · simp [hr]
  · simp [hr, zero_pow]

/-! ### The evaluation cycles sum to the original twisted evaluation cycle -/

set_option linter.style.haveILetI false in
/-- The sum over the `u^r`-coefficients of the flow evaluation cycle parts is the original
twisted evaluation cycle (the `u = 1` evaluation of the flow cycle). -/
theorem qrrFlowTwistedEvaluationCyclePart_sum (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ) :
    ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
      qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r =
        qrrTwistedEvaluationCycle F W hW V n β b j := by
  have hFnProps := schemePower_projective_integral F n
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsSeparated (schemePower F.over n).hom := hFnProps.2.2.2.2.1
  letI : LocallyOfFiniteType (schemePower F.over n).hom := hFnProps.2.2.2.1
  letI : QuasiCompact (schemePower F.over n).hom := hFnProps.2.2.2.2.2
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  unfold qrrFlowTwistedEvaluationCyclePart
  show ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (schemePower F.over n).left (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))).toIntLinearMap
          (chowProperPushforward ℂ (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)) (stableMapDMRealization_dm F n β) (schemeStackOver_dm_ft (schemePower F.over n)) (evaluationProductMorphism F n β) (properDMStack_hom_isProper (stableMapDMRealization_dm F n β) (schemeStackOver_dm_ft (schemePower F.over n)) ((stableMapDMRealization_properties.{0} F n β).2.2.2.2.2) (evaluationProductMorphism F n β))
            (qrrFlowTwistingOperation n β W hW V j r (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ))
              (DirectSum.component ℚ ℤ
                 (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
                 (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ))
                 (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
                   (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
                     (Stack.gwVirtualDimension F n β) (virtualFundamentalClass F n β (Stack.gwVirtualDimension F n β))))))) =
      LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (schemePower F.over n).left (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))).toIntLinearMap
        (chowProperPushforward ℂ (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)) (stableMapDMRealization_dm F n β) (schemeStackOver_dm_ft (schemePower F.over n)) (evaluationProductMorphism F n β) (properDMStack_hom_isProper (stableMapDMRealization_dm F n β) (schemeStackOver_dm_ft (schemePower F.over n)) ((stableMapDMRealization_properties.{0} F n β).2.2.2.2.2) (evaluationProductMorphism F n β))
          (Stack.qrrTwistingOperation n β W hW V j (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ))
            (DirectSum.component ℚ ℤ
                 (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
                 (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ))
                 (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
                   (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
                     (Stack.gwVirtualDimension F n β) (virtualFundamentalClass F n β (Stack.gwVirtualDimension F n β)))))))
  rw [← map_sum, ← map_sum]
  congr 1
  congr 1
  exact qrrFlowTwistingOperation_sum n β W hW V j (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ))
    (DirectSum.component ℚ ℤ
                 (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
                 (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ))
                 (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
                   (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
                     (Stack.gwVirtualDimension F n β) (virtualFundamentalClass F n β (Stack.gwVirtualDimension F n β)))))



/-! ### The fixed-class component at `u = 1` -/

set_option linter.style.haveILetI false in
/-- The fixed-class component of the flow correlator, evaluated at `u = 1`, is the fixed-class
component of the twisted correlator. -/
theorem qrrFlowTwistedCorrelator_fst_evalOne (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    Polynomial.eval 1 ((qrrFlowTwistedCorrelator F W hW V n b).1 β a) =
      (qrrTwistedCorrelator F W hW V n b).1 β a := by
  classical
  have hFnProps := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  have h1 : (qrrFlowTwistedCorrelator F W hW V n b).1 β a =
      ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
          (LinearMap.restrictScalars ℂ (Polynomial.monomial r :
              Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
            (Polynomial.monomial j) ∘ₗ
            ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
              (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
              (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r))).comp
              (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))) a := rfl
  have h2 : (qrrTwistedCorrelator F W hW V n b).1 β a =
      ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        (Polynomial.monomial j).comp
          ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
            (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
            (qrrTwistedEvaluationCycle F W hW V n β b j))).comp
            (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))) a := rfl
  have hdist : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (Polynomial ℂ)),
      Polynomial.eval 1 (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval 1 (f i) :=
    fun s f => map_sum (Polynomial.evalRingHom 1) f s
  have hfold : ∀ (r j : ℕ) (c : ℂ),
      (LinearMap.restrictScalars ℂ (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ)))
        ((Polynomial.monomial j) c) =
        ((LinearMap.restrictScalars ℂ (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
          (Polynomial.monomial j)) c :=
    fun r j c => rfl
  rw [h1, h2]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [hdist]
  refine Finset.sum_congr rfl fun j (_ : j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1)) => ?_
  rw [hdist]
  simp_rw [hfold, flowMono_eval_one, LinearMap.applyₗ'_apply_apply]
  rw [← map_sum (Polynomial.monomial j)
    (fun x => ((totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))) ((externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n)) a))
      (projectiveCycleClassTotal (schemePower F.over n)
        (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
        (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j x)))
    (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support]
  congr 1
  rw [← map_sum (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))
      ((externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n)) a))
    (fun x => projectiveCycleClassTotal (schemePower F.over n)
      (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
      (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j x))
    (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support]
  rw [← map_sum (projectiveCycleClassTotal (schemePower F.over n)
      (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)))
    (fun x => qrrFlowTwistedEvaluationCyclePart F W hW V n β b j x)
    (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support]
  congr 1
  congr 1
  exact qrrFlowTwistedEvaluationCyclePart_sum F W hW V n β b j

/-! ### The constant coefficient and evaluation at the flow parameter `u = 0` -/

/-- The constant coefficient in `u` of the flow twisting operation of degree `j` is `1` for
`j = 0` and `0` otherwise. -/
theorem qrrFlowTwistingOperationTotal_coeff_zero (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) :
    (Stack.qrrFlowTwistingOperationTotal n β W hW V j).coeff 0 =
      if j = 0 then 1 else 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa only [Polynomial.coe_evalRingHom] using
    coeff_flowTwistTwistingOperationTotal_evalZero n β W hW V j

/-- The `u^0` flow operation of degree `0` is the identity. -/
theorem qrrFlowTwistingOperation_zero_zero_applied (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (m : ℤ)
    (x : rationalChowGroup (stableMapDMRealization Y n β).X m) :
    Stack.qrrFlowTwistingOperation n β W hW V 0 0 m x =
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - ((0 : ℕ) : ℤ))
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
          m x) := by
  simp [Stack.qrrFlowTwistingOperation, qrrFlowTwistingOperationTotal_coeff_zero]

/-- The `u^0` flow operation of positive degree vanishes. -/
theorem qrrFlowTwistingOperation_pos_zero (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme)
    {j : ℕ} (hj : j ≠ 0) (m : ℤ) :
    Stack.qrrFlowTwistingOperation n β W hW V j 0 m = 0 := by
  simp [Stack.qrrFlowTwistingOperation, qrrFlowTwistingOperationTotal_coeff_zero, hj]

/-- The `j = 0` twisting operation is the identity. -/
theorem qrrTwistingOperation_zero_zero_applied (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (m : ℤ)
    (x : rationalChowGroup (stableMapDMRealization Y n β).X m) :
    Stack.qrrTwistingOperation n β W hW V 0 m x =
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - ((0 : ℕ) : ℤ))
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
          m x) := by
  simp [Stack.qrrTwistingOperation, Stack.qrrTwistingOperationTotal_zero]

/-- For the empty weight set, the twisting operation of positive degree vanishes. -/
theorem qrrTwistingOperationTotal_empty_pos (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (j : ℕ) (hj : j ≠ 0) :
    Stack.qrrTwistingOperationTotal n β (∅ : Finset ℤ) (Finset.notMem_empty 0)
      (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) j = 0 := by
  let V0 : (∅ : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme :=
    fun α => absurd α.2 (Finset.notMem_empty α.1)
  let ch : (∅ : Finset ℤ) × ℕ → Module.End ℚ
      (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) :=
    fun p => stableMapIndexChernCharacterTotal n β
      ((normalChartEtaleModule Y.scheme).obj (V0 p.1).obj)
      (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V0 p.1)) p.2
  let A := Algebra.adjoin ℚ (Set.range ch)
  have hA : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℚ <| by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact stableMapIndexChernCharacterTotal_commute _ _ _ _ a.2 b.2
  letI : CommRing A := { Algebra.semiringToRing ℚ with mul_comm := hA.is_comm.comm }
  let s : (∅ : Finset ℤ) → PowerSeries A := fun α => PowerSeries.mk fun k =>
    if k = 0 then 0
    else ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
      (⟨ch (α, k), Algebra.subset_adjoin ⟨(α, k), rfl⟩⟩ : A)
  have hprod : (∏ α : (∅ : Finset ℤ), (PowerSeries.exp ℚ).subst (s α)) = 1 :=
    Finset.prod_eq_one fun α _ => (Finset.notMem_empty α.1 α.2).elim
  change ((PowerSeries.coeff j
    (∏ α : (∅ : Finset ℤ), (PowerSeries.exp ℚ).subst (s α)) : A) :
      Module.End ℚ (DirectSum ℤ fun m =>
        rationalChowGroup (stableMapDMRealization Y n β).X m)) = 0
  rw [hprod, PowerSeries.coeff_one, ite_eq_right hj]
  rfl

/-- For the empty weight set, the twisting operation of positive degree vanishes. -/
theorem qrrTwistingOperation_empty_pos (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {j : ℕ} (hj : j ≠ 0) (m : ℤ) :
    Stack.qrrTwistingOperation n β (∅ : Finset ℤ) (Finset.notMem_empty 0)
      (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) j m = 0 := by
  unfold Stack.qrrTwistingOperation
  rw [qrrTwistingOperationTotal_empty_pos n β j hj]
  simp

/-- The empty-twist evaluation cycle of positive `λ`-degree vanishes. -/
theorem qrrTwistedEvaluationCycle_empty_pos
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ) (hj : j ≠ 0) :
    qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
      (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n β b j = 0 := by
  unfold qrrTwistedEvaluationCycle
  dsimp only
  rw [qrrTwistingOperation_empty_pos (Y := F) n β hj]
  simp

/-- The flow evaluation cycle at `(j, r) = (0, 0)` is the empty-twist evaluation cycle at
`j = 0`. -/
theorem qrrFlowTwistedEvaluationCyclePart_zero_zero
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) :
    qrrFlowTwistedEvaluationCyclePart F W hW V n β b 0 0 =
      qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n β b 0 := by
  unfold qrrFlowTwistedEvaluationCyclePart qrrTwistedEvaluationCycle
  dsimp only
  congr 1
  simp [Stack.qrrFlowTwistingOperation, qrrFlowTwistingOperationTotal_coeff_zero,
    Stack.qrrTwistingOperation, Stack.qrrTwistingOperationTotal_zero,
    DirectSum.component.lof_self, Int.sub_zero]

/-- The flow evaluation cycle at positive `j` and `r = 0` vanishes. -/
theorem qrrFlowTwistedEvaluationCyclePart_pos_zero
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ) (hj : j ≠ 0) :
    qrrFlowTwistedEvaluationCyclePart F W hW V n β b j 0 = 0 := by
  unfold qrrFlowTwistedEvaluationCyclePart
  dsimp only
  rw [qrrFlowTwistingOperation_pos_zero (Y := F) n β W hW V hj]
  simp

/-- The `u = 0` evaluation of the fixed-class flow correlator is the untwisted fixed-class
correlator. -/
theorem qrrFlowTwistedCorrelator_fst_evalZero (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    Polynomial.eval 0 ((qrrFlowTwistedCorrelator F W hW V n b).1 β a) =
      (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a := by
  classical
  have hFnProps := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  have h1 : (qrrFlowTwistedCorrelator F W hW V n b).1 β a =
      ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
          (LinearMap.restrictScalars ℂ (Polynomial.monomial r :
              Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
            (Polynomial.monomial j) ∘ₗ
            ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
              (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
              (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r))).comp
              (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))) a := rfl
  have h2 : (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a =
      ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        (Polynomial.monomial j).comp
          ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
            (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
            (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
              (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1))
              n β b j))).comp
            (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))) a := rfl
  have hdist : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (Polynomial ℂ)),
      Polynomial.eval 0 (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval 0 (f i) :=
    fun s f => map_sum (Polynomial.evalRingHom 0) f s
  have hfold : ∀ (r j : ℕ) (c : ℂ),
      (LinearMap.restrictScalars ℂ (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ)))
        ((Polynomial.monomial j) c) =
        ((LinearMap.restrictScalars ℂ (Polynomial.monomial r :
          Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
          (Polynomial.monomial j)) c :=
    fun r j c => rfl
  rw [h1, h2]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [hdist]
  refine Finset.sum_congr rfl fun j (_ : j ∈ Finset.range
    ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1)) => ?_
  rw [hdist]
  simp_rw [hfold, flowMono_eval_zero, LinearMap.applyₗ'_apply_apply]
  by_cases hj : j = 0
  · subst hj
    by_cases h0 : (0 : ℕ) ∈
        (Stack.qrrFlowTwistingOperationTotal n β W hW V 0).support
    · rw [Finset.sum_eq_single 0]
      · rw [if_pos rfl, qrrFlowTwistedEvaluationCyclePart_zero_zero]
      · intro r _ hr
        rw [if_neg hr]
      · intro hnot
        exact absurd h0 hnot
    · have hcoeff0 : (Stack.qrrFlowTwistingOperationTotal n β W hW V 0).coeff 0 = 0 := by
        by_contra hne
        exact h0 (Polynomial.mem_support_iff.mpr hne)
      have hop : Stack.qrrFlowTwistingOperation n β W hW V 0 0
          (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)) = 0 := by
        unfold Stack.qrrFlowTwistingOperation
        rw [hcoeff0]
        simp
      have hcyc0 : qrrFlowTwistedEvaluationCyclePart F W hW V n β b 0 0 = 0 := by
        unfold qrrFlowTwistedEvaluationCyclePart
        dsimp only
        rw [hop]
        simp
      have hsum0 : (∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V 0).support,
          if r = 0 then
            (Polynomial.monomial 0)
              ((totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n))))
                ((externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n)) a)
                (projectiveCycleClassTotal (schemePower F.over n)
                  (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ))
                  (qrrFlowTwistedEvaluationCyclePart F W hW V n β b 0 r)))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr0 : r ≠ 0 := fun h => h0 (h ▸ hr)
        rw [if_neg hr0]
      rw [hsum0]
      have heqcycle := qrrFlowTwistedEvaluationCyclePart_zero_zero F W hW V n β b
      rw [← heqcycle, hcyc0]
      simp
  · rw [Finset.sum_eq_zero]
    · rw [qrrTwistedEvaluationCycle_empty_pos F n β b j hj]
      simp
    · intro r _
      by_cases hr : r = 0
      · subst hr
        rw [if_pos rfl, qrrFlowTwistedEvaluationCyclePart_pos_zero F W hW V n β b j hj]
        simp
      · rw [if_neg hr]

/-- The `u = 1` evaluation of the numerical-class flow correlator is the twisted numerical-class
correlator. -/
theorem qrrFlowTwistedCorrelator_snd_evalOne (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (b : Fin n → ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    Polynomial.eval 1 ((qrrFlowTwistedCorrelator F W hW V n b).2 d a) =
      (qrrTwistedCorrelator F W hW V n b).2 d a := by
  classical
  have hmap1 : (qrrFlowTwistedCorrelator F W hW V n b).2 d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β := rfl
  have h1 : (qrrFlowTwistedCorrelator F W hW V n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β a := by
    rw [hmap1]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have h2 : (qrrTwistedCorrelator F W hW V n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrTwistedCorrelator F W hW V n b).1 β a :=
    qrrTwistedCorrelator_snd_apply_eq_sum F hW V n d a b
  rw [h1, h2]
  have hmapSum : Polynomial.eval 1
      (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β a) =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        Polynomial.eval 1 ((qrrFlowTwistedCorrelator F W hW V n b).1 β a) :=
    map_sum (Polynomial.evalRingHom (1 : Polynomial ℂ)) _ _
  rw [hmapSum]
  exact Finset.sum_congr rfl fun β _ => qrrFlowTwistedCorrelator_fst_evalOne F W hW V n β b a

/-- The `u = 0` evaluation of the numerical-class flow correlator is the untwisted
numerical-class correlator. -/
theorem qrrFlowTwistedCorrelator_snd_evalZero (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (b : Fin n → ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    Polynomial.eval 0 ((qrrFlowTwistedCorrelator F W hW V n b).2 d a) =
      (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d a := by
  classical
  have hmap1 : (qrrFlowTwistedCorrelator F W hW V n b).2 d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β := rfl
  have h1 : (qrrFlowTwistedCorrelator F W hW V n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β a := by
    rw [hmap1]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have h2 : (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
          (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a :=
    qrrTwistedCorrelator_snd_apply_eq_sum F (W := (∅ : Finset ℤ)) (Finset.notMem_empty 0)
      (fun α : (∅ : Finset ℤ) => absurd α.2 (Finset.notMem_empty α.1)) n d a b
  rw [h1, h2]
  have hmapSum : Polynomial.eval 0
      (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β a) =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        Polynomial.eval 0 ((qrrFlowTwistedCorrelator F W hW V n b).1 β a) :=
    map_sum (Polynomial.evalRingHom (0 : Polynomial ℂ)) _ _
  rw [hmapSum]
  exact Finset.sum_congr rfl fun β _ =>
    qrrFlowTwistedCorrelator_fst_evalZero F W hW V n β b a

/-! ### Expansion of the fixed-class correlator and degree vanishing -/

/-- Expand the fixed-class flow correlator as a double sum of monomials in the outer and inner
variables. -/
theorem qrrFlowTwistedCorrelator_fst_expand (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left :=
      (schemePower_projective_integral F n).1
    letI : IsLocallyNoetherian (schemePower F.over n).left :=
      (schemePower_projective_integral F n).2.1
    letI : IsProjective (schemePower F.over n).hom :=
      (schemePower_projective_integral F n).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F n).2.2.2.1
    (qrrFlowTwistedCorrelator F W hW V n b).1 β a =
      ∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
          ((LinearMap.restrictScalars ℂ (Polynomial.monomial r :
                Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
            (Polynomial.monomial j))
            ((((LinearMap.applyₗ' ℂ) (projectiveCycleClassTotal (schemePower F.over n)
              (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
              (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r))).comp
              (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))
              (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n) a)) := by
  classical
  have hFnProps := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  have h1 : (qrrFlowTwistedCorrelator F W hW V n b).1 β a =
      ((∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        ∑ r ∈ (Stack.qrrFlowTwistingOperationTotal n β W hW V j).support,
          (LinearMap.restrictScalars ℂ (Polynomial.monomial r :
              Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial (Polynomial ℂ))).comp
            (Polynomial.monomial j) ∘ₗ
            ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
              (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
              (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r))).comp
              (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))).compMultilinearMap
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n))) a := rfl
  rw [h1]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply]

/-- The scalar pairing of a cycle class in `CH_k(F^n)` against the external cup product of
homogeneous insertions vanishes when the degree mismatch is nonzero. -/
theorem projectiveCycleClassTotal_pairing_eq_zero_of_homogeneous_degree
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ)
    (z : let D : ℤ := Stack.gwVirtualDimension F n β
         letI : IsLocallyNoetherian (schemePower F.over n).left :=
           (schemePower_projective_integral F n).2.1
         TensorProduct ℤ ℚ
           (Chow.ChowGroup (schemePower F.over n).left (D - ∑ i, (b i : ℤ) - (j : ℤ))))
    (e : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (hdeg : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun r => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) r) (e i))
    (hne : (∑ i, (e i : ℤ)) ≠
      2 * (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left :=
      (schemePower_projective_integral F n).1
    letI : IsLocallyNoetherian (schemePower F.over n).left :=
      (schemePower_projective_integral F n).2.1
    letI : IsProjective (schemePower F.over n).hom :=
      (schemePower_projective_integral F n).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F n).2.2.2.1
    ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
      (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)) z)).comp
      (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))
      (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n) a) = 0 := by
  classical
  have ha : a = fun i => DirectSum.of _ (e i)
      ((DirectSum.component ℂ ℕ (fun r =>
        (TopCat.of (ComplexPoint F.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) (e i)) (a i)) := by
    funext i
    obtain ⟨x, hx⟩ := DirectSum.mem_summand.mp (hdeg i)
    rw [← hx]
    simp only [← DirectSum.lof_eq_of ℂ]
    simp only [DirectSum.component.lof_self]
  have hFnProps := schemePower_projective_integral F n
  let _ : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  let _ : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  let _ : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  let _ : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  let _ : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (CommRingCat.of ℂ)) :=
    hFnProps.2.2.2.1
  have htrans : ∀ (mm m' : ℤ) (h : mm = m')
      (w : TensorProduct ℤ ℚ
        (Chow.ChowGroup (schemePower F.over n).left mm))
      (g : ∀ t : ℤ, TensorProduct ℤ ℚ
        (Chow.ChowGroup (schemePower F.over n).left t) →ₗ[ℚ]
        ⨁ (r : ℕ), ↥(Homology ℚ (TopCat.of (ComplexPoint (schemePower F.over n))) r)),
      g mm w = g m' (h ▸ w) := by
    intro mm m' h w g
    cases h
    rfl
  by_cases hkneg : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ) < 0
  · obtain ⟨r, hr⟩ := Int.eq_negSucc_of_lt_zero hkneg
    rw [htrans (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)) (Int.negSucc r) hr z
      (projectiveCycleClassTotal (schemePower F.over n))]
    rw [(projectiveCycleClassTotal_apply (schemePower F.over n)).2 r (hr ▸ z)]
    simp
  · have hk0 : 0 ≤ Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ) :=
      le_of_not_gt hkneg
    obtain ⟨nn, hnn⟩ := Int.eq_ofNat_of_zero_le hk0
    have hnn' : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ) = Int.ofNat nn := by
      rw [← Int.ofNat_eq_natCast]
      exact hnn
    rw [htrans (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)) (Int.ofNat nn) hnn' z
      (projectiveCycleClassTotal (schemePower F.over n))]
    have h1 : projectiveCycleClassTotal (schemePower F.over n) (Int.ofNat nn) (hnn' ▸ z) =
        DirectSum.lof ℚ ℕ (fun r =>
          ↥(Homology ℚ (TopCat.of (ComplexPoint (schemePower F.over n))) r))
          (2 * nn)
          (projectiveCycleClass (schemePower F.over n) (Int.ofNat nn) (hnn' ▸ z)) :=
      (projectiveCycleClassTotal_apply (schemePower F.over n)).1 nn (hnn' ▸ z)
    rw [h1, LinearMap.comp_apply, LinearMap.applyₗ'_apply_apply,
      totalMixedKroneckerPairing_lof_snd]
    have hcomp : DirectSum.component ℂ ℕ
        (fun r => (TopCat.of (ComplexPoint (schemePower F.over n))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) (2 * nn)
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n) a) = 0 := by
      rw [ha]
      refine externalCupProduct_component_eq_zero ℂ n
        (Stack.schemePowerProjTop F.over n) e (fun i => (DirectSum.component ℂ ℕ (fun r =>
          (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) r) (e i)) (a i)) (2 * nn) ?_
      intro heq
      exfalso
      have h2 : 2 * (nn : ℤ) = ∑ i, (e i : ℤ) := by exact_mod_cast heq
      apply hne
      rw [hnn']
      omega
    rw [hcomp]
    simp

/-- The fixed-class flow correlator vanishes when the virtual dimension is smaller than the
total `ψ`-power. -/
theorem qrrFlowTwistedCorrelator_fst_eq_zero_of_lt_sum (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (h : Stack.gwVirtualDimension F n β < ∑ i, (b i : ℤ)) :
    (qrrFlowTwistedCorrelator F W hW V n b).1 β a = 0 := by
  classical
  have hFnProps := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (CommRingCat.of ℂ)) :=
    hFnProps.2.2.2.1
  have hneg : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) < 0 := by omega
  have htoNat : (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat = 0 :=
    Int.toNat_eq_zero.mpr hneg.le
  have hneg' : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (0 : ℤ) < 0 := by
    omega
  have hmap : ∀ {k : ℤ}, k < 0 →
      ∀ z : TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower F.over n).left k),
        projectiveCycleClassTotal (schemePower F.over n) k z = 0 := by
    intro k hk z
    obtain ⟨t, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    simp [projectiveCycleClassTotal]
  rw [qrrFlowTwistedCorrelator_fst_expand]
  rw [htoNat, Finset.range_one]
  simp only [Finset.sum_singleton]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hproj : projectiveCycleClassTotal (schemePower F.over n)
      (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (0 : ℤ))
      (qrrFlowTwistedEvaluationCyclePart F W hW V n β b 0 r) = 0 :=
    hmap hneg' _
  simp [hproj]

/-- The numerical-class flow correlator vanishes for large total `ψ`-power. -/
theorem qrrFlowTwistedCorrelator_snd_bound (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    ∀ n (d : effectiveNumericalCurveClasses F.structureMap), ∃ B : ℕ,
      ∀ (k : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        B < ∑ i, k i → (qrrFlowTwistedCorrelator F W hW V n k).2 d a = 0 := by
  intro n d
  classical
  let s := (representedStableMapHomologyClasses_finite F d).toFinset
  refine ⟨s.sup (fun β => (Stack.gwVirtualDimension F n β).toNat), fun k a hsum => ?_⟩
  have hmap : (qrrFlowTwistedCorrelator F W hW V n k).2 d =
      ∑ β ∈ s, (qrrFlowTwistedCorrelator F W hW V n k).1 β := rfl
  have hval : (qrrFlowTwistedCorrelator F W hW V n k).2 d a =
      ∑ β ∈ s, (qrrFlowTwistedCorrelator F W hW V n k).1 β a := by
    rw [hmap]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hval]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hle : (Stack.gwVirtualDimension F n β).toNat ≤
      s.sup (fun β => (Stack.gwVirtualDimension F n β).toNat) :=
    Finset.le_sup (f := fun β => (Stack.gwVirtualDimension F n β).toNat) hβ
  have hDle : Stack.gwVirtualDimension F n β ≤
      ((Stack.gwVirtualDimension F n β).toNat : ℤ) := by
    by_cases h0 : 0 ≤ Stack.gwVirtualDimension F n β
    · rw [Int.toNat_of_nonneg h0]
    · have hneg : Stack.gwVirtualDimension F n β < 0 := lt_of_not_ge h0
      have : (Stack.gwVirtualDimension F n β).toNat = 0 := Int.toNat_eq_zero.mpr hneg.le
      omega
  have hlt : Stack.gwVirtualDimension F n β < ∑ i, (k i : ℤ) := by
    have hsum' : ((s.sup (fun β => (Stack.gwVirtualDimension F n β).toNat) : ℕ) : ℤ) <
        ∑ i, (k i : ℤ) := by
      exact_mod_cast hsum
    have hle' : ((Stack.gwVirtualDimension F n β).toNat : ℤ) ≤
        ((s.sup (fun β => (Stack.gwVirtualDimension F n β).toNat) : ℕ) : ℤ) := by
      exact_mod_cast hle
    omega
  exact qrrFlowTwistedCorrelator_fst_eq_zero_of_lt_sum F W hW V n β k a hlt

/-- The fixed-class flow correlator vanishes on insertions of odd total degree. -/
theorem qrrFlowTwistedCorrelator_fst_eq_zero_of_odd (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (e : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (hdeg : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun r => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) r) (e i))
    (hodd : Odd (∑ i, e i)) :
    (qrrFlowTwistedCorrelator F W hW V n b).1 β a = 0 := by
  classical
  have hFnProps := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  letI : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  letI : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  letI : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  rw [qrrFlowTwistedCorrelator_fst_expand]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
  have hne : (∑ i, (e i : ℤ)) ≠
      2 * (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ)) := by
    intro h
    obtain ⟨m, hm⟩ := hodd
    have hcast : ((∑ i, e i : ℕ) : ℤ) = ∑ i, (e i : ℤ) := by push_cast; rfl
    omega
  rw [projectiveCycleClassTotal_pairing_eq_zero_of_homogeneous_degree F n β b j
    (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r) e a hdeg hne]
  simp

/-- The numerical-class flow correlator vanishes on insertions of odd total degree. -/
theorem qrrFlowTwistedCorrelator_snd_eq_zero_of_odd (F : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap) (b : Fin n → ℕ)
    (e : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (hdeg : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun r => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) r) (e i))
    (hodd : Odd (∑ i, e i)) :
    (qrrFlowTwistedCorrelator F W hW V n b).2 d a = 0 := by
  classical
  have hmap : (qrrFlowTwistedCorrelator F W hW V n b).2 d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β := rfl
  have hval : (qrrFlowTwistedCorrelator F W hW V n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β a := by
    rw [hmap]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hval]
  refine Finset.sum_eq_zero fun β _ => ?_
  exact qrrFlowTwistedCorrelator_fst_eq_zero_of_odd F W hW V n β b e a hdeg hodd

end HodgeAtoms
