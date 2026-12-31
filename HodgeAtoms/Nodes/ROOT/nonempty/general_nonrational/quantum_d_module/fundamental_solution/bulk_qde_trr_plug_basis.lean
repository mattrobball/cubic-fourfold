module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Basis.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Tactic.Ring
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- For a nondegenerate pairing `B : H ≃ₗ ℂ H*`, the contraction of two linear functionals
over the dual basis of `B` is independent of the chosen basis of `H`. -/
theorem dualBasis_contraction_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : Module.Basis ι ℂ H) (b : Module.Basis κ ℂ H) (F G : H →ₗ[ℂ] ℂ) :
    ∑ e : ι, F (u e) * G (B.symm (Module.Basis.coord u e)) =
      ∑ f : κ, F (b f) * G (B.symm (Module.Basis.coord b f)) := by
  classical
  have hdual : ∀ f : κ, B.symm (Module.Basis.coord b f) =
      ∑ e : ι, b.repr (u e) f • B.symm (Module.Basis.coord u e) := by
    intro f
    apply B.injective
    have hBs : B (∑ e : ι, b.repr (u e) f • B.symm (Module.Basis.coord u e)) =
        ∑ e : ι, b.repr (u e) f • Module.Basis.coord u e := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [map_smul, B.apply_symm_apply]
    rw [hBs, B.apply_symm_apply]
    apply u.ext
    intro e'
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    rw [Finset.sum_eq_single e']
    · simp
    · intro e _ hne
      have hne' : e' ≠ e := fun h => hne h.symm
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ e') h
  have hcoeff : ∀ e e' : ι,
      (∑ f : κ, u.repr (b f) e' * b.repr (u e) f) = if e' = e then 1 else 0 := by
    intro e e'
    rw [Finset.sum_congr rfl (fun f _ => mul_comm _ _)]
    rw [Module.Basis.sum_repr_mul_repr' (b := u) (b' := b) (x := u e) (i := e')]
    rw [Module.Basis.repr_self_apply]
    by_cases h : e' = e
    · subst h
      simp
    · have hne : e ≠ e' := fun h' => h h'.symm
      rw [if_neg hne, if_neg h]
  have hRHS : ∑ f : κ, F (b f) * G (B.symm (Module.Basis.coord b f)) =
      ∑ e : ι, F (u e) * G (B.symm (Module.Basis.coord u e)) := by
    calc ∑ f : κ, F (b f) * G (B.symm (Module.Basis.coord b f))
        = ∑ f : κ, (∑ e' : ι, u.repr (b f) e' * F (u e')) *
            (∑ e : ι, b.repr (u e) f * G (B.symm (Module.Basis.coord u e))) := by
          apply Finset.sum_congr rfl
          intro f _
          have hF : F (b f) = ∑ e' : ι, u.repr (b f) e' * F (u e') := by
            conv_lhs => rw [← u.sum_repr (b f)]
            simp only [map_sum, map_smul, smul_eq_mul]
          have hG : G (B.symm (Module.Basis.coord b f)) =
              ∑ e : ι, b.repr (u e) f * G (B.symm (Module.Basis.coord u e)) := by
            rw [hdual f, map_sum]
            apply Finset.sum_congr rfl
            intro e _
            rw [map_smul, smul_eq_mul]
          rw [hF, hG]
      _ = ∑ f : κ, ∑ e' : ι, ∑ e : ι,
            (u.repr (b f) e' * F (u e')) *
              (b.repr (u e) f * G (B.symm (Module.Basis.coord u e))) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.sum_mul_sum]
      _ = ∑ e' : ι, ∑ e : ι, ∑ f : κ,
            (u.repr (b f) e' * F (u e')) *
              (b.repr (u e) f * G (B.symm (Module.Basis.coord u e))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro e' _
          rw [Finset.sum_comm]
      _ = ∑ e' : ι, ∑ e : ι, F (u e') * G (B.symm (Module.Basis.coord u e)) *
            (∑ f : κ, u.repr (b f) e' * b.repr (u e) f) := by
          apply Finset.sum_congr rfl
          intro e' _
          apply Finset.sum_congr rfl
          intro e _
          have hmul := Finset.mul_sum (s := Finset.univ)
            (f := fun f : κ => u.repr (b f) e' * b.repr (u e) f)
            (a := F (u e') * G (B.symm (Module.Basis.coord u e)))
          rw [hmul]
          apply Finset.sum_congr rfl
          intro f _
          ring
      _ = ∑ e' : ι, F (u e') * G (B.symm (Module.Basis.coord u e')) := by
          apply Finset.sum_congr rfl
          intro e' _
          rw [Finset.sum_eq_single e']
          · simp only [hcoeff e' e', if_true, mul_one]
          · intro e _ hne
            have hne' : e' ≠ e := fun h => hne h.symm
            rw [hcoeff e e', if_neg hne', mul_zero]
          · intro h
            exact absurd (Finset.mem_univ e') h
  exact hRHS.symm

/-- The pairing from `OrdinaryFundamentalSolutionInputs` agrees with rational integration of the
product, extended to complex coefficients. -/
theorem ordinaryPairing_eq_rationalIntegration
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r => ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration (TopologicalSpace.dim Y.over.left) Y.over).comp
        (DirectSum.congrLinearEquiv eQ).toLinearMap
    B (DirectSum.map (rationalToComplexCohomology TY) x)
      (DirectSum.map (rationalToComplexCohomology TY) y) = (integral (x * y) : ℂ) := by
  intro TY H eQ integral
  classical
  let N := TopologicalSpace.dim Y.over.left
  let change : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.map (rationalToComplexCohomology TY)
  let γ : Fin 3 → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    ![change x, change y, change 1]
  have hpair : B (change x) (change y) =
      ((descendantCorrelators Y 3 (fun _ => 0)).2 0 ![x, y, 1] : ℚ) := hIn.1 x y
  rw [descendantNumericalCorrelator_zero] at hpair
  rw [descendantCorrelators_one_cast_eq_primaryCorrelator Y 3 0 ![x, y, 1]] at hpair
  have htuple : (DirectSum.map (rationalToComplexCohomology TY) ∘ ![x, y, 1]) = γ := by
    funext i
    fin_cases i <;> rfl
  rw [htuple] at hpair
  have hthree := degreeZero_threePoint_correlator Y N γ
  dsimp only at hthree
  rw [hthree] at hpair
  have hcup : externalCupProduct ℂ 3 (fun _ : Fin 3 => 𝟙 TY) γ = change (x * y) := by
    have hγ : γ = ![change x, change y, change 1] := rfl
    rw [hγ, externalCupProduct_id_three TY (change x) (change y) (change 1)]
    dsimp only [change]
    rw [rationalToComplexMap_one (ComplexPoint Y.over), mul_one,
      rationalToComplexMap_mul (ComplexPoint Y.over) x y]
  rw [hcup] at hpair
  rw [← rationalFundamentalClass_eq_analytic_orientation N Y.over] at hpair
  have htop : DirectSum.component ℂ ℕ
      (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * N)
        (change (x * y)) =
      rationalToComplexCohomology TY (2 * N) ((x * y) (2 * N)) := by
    dsimp only [change]
    rfl
  rw [htop] at hpair
  have hrat := rationalIntegration_eq_mixedKroneckerPairing Y N (x * y)
  dsimp only at hrat
  have hcompat := liebermanRationalStructurePairingCompatibility TY (2 * N)
    ((x * y) (2 * N)) (rationalFundamentalClass N Y.over)
  exact hpair.trans (hcompat.trans (congrArg (fun q : ℚ => (q : ℂ)) hrat.symm))

end HodgeAtoms
