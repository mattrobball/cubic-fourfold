module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_correlator_zero_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.transport
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The zero-curve coefficient of a restricted product with one basis column equals the
coordinatewise cup product with that basis column, as a constant polynomial vector. -/
theorem restrictedProduct_basis_zero_poly
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φH : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (i j : Fin (L + 1)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let toHC := complexBettiToTauCeti T
    let V := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ) M energy
    let b := (quantumPoincareBasis Y φ).1
    let coeff0 : Cbar →ₗ[ℂ] MvPowerSeries V ℂ :=
      { toFun := fun a => a.coeff 0
        map_add' := fun a b => TauCeti.NovikovSeries.coeff_add a b 0
        map_smul' := fun c a => TauCeti.NovikovSeries.coeff_smul c a 0 }
    let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
    TensorProduct.map LinearMap.id coeff0
      (restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
        (b i ⊗ₜ[ℂ] (1 : Cbar)) (b j ⊗ₜ[ℂ] (1 : Cbar))) =
      TensorProduct.map LinearMap.id coeffToSeries
        (toHC.symm (toHC (b i) * toHC (b j)) ⊗ₜ[ℂ]
          (1 : MvPolynomial V ℂ)) := by
  classical
  intro T toHC V M energy Cbar b coeff0 coeffToSeries
  let xij := toHC.symm (toHC (b i) * toHC (b j))
  let d : Fin (L + 1) → ℂ := fun k =>
    numericalPrimaryCorrelator Y 3 0 ![toHC (b i), toHC (b j), toHC (b k)]
  have hd : ∀ k, d k = (canonicalPoincarePairing Y).1 xij (b k) := fun k =>
    numericalPrimaryCorrelator_basis_eq_pairing Y φ i j k
  have hbase := restrictedProduct_basis_zero_curve_coeff Y A hA s m hms φH L φ i j
  have hCmap : ∀ a : ℂ, coeffToSeries (MvPolynomial.C a) = MvPowerSeries.C a := by
    intro a
    change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ))
      (MvPolynomial.C a) = MvPowerSeries.C a
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_C]
    rw [MvPowerSeries.map_C, Algebra.algebraMap_self_apply]
  have hpoly : (∑ k : Fin (L + 1),
      ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ] MvPolynomial.C (d k)) =
      xij ⊗ₜ[ℂ] (1 : MvPolynomial V ℂ) := by
    have hterm : ∀ k : Fin (L + 1),
        ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ] MvPolynomial.C (d k) =
        (d k • ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k) ⊗ₜ[ℂ]
          (1 : MvPolynomial V ℂ) := by
      intro k
      have hC : MvPolynomial.C (d k) = d k • (1 : MvPolynomial V ℂ) := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [hC]
      exact (TensorProduct.smul_tmul (d k)
        (((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k) (1 : MvPolynomial V ℂ)).symm
    simp_rw [hterm]
    rw [← TensorProduct.sum_tmul]
    have hsum_eq :
        (∑ k : Fin (L + 1), d k •
          ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
            (quantumPoincareBasis Y φ).1) k) =
        ∑ k : Fin (L + 1),
          (canonicalPoincarePairing Y).1 xij (b k) •
            ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
              (quantumPoincareBasis Y φ).1) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hd k]
    rw [hsum_eq, quantumPoincareDual_expansion Y φ xij]
  calc
    TensorProduct.map LinearMap.id coeff0
        (restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
          (b i ⊗ₜ[ℂ] (1 : Cbar)) (b j ⊗ₜ[ℂ] (1 : Cbar)))
        = ∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
            (MvPowerSeries.C (d k)) := hbase
    _ = ∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
            coeffToSeries (MvPolynomial.C (d k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hCmap]
    _ = TensorProduct.map LinearMap.id coeffToSeries
          (∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
            MvPolynomial.C (d k)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [TensorProduct.map_tmul, LinearMap.id_apply]
    _ = TensorProduct.map LinearMap.id coeffToSeries
          (xij ⊗ₜ[ℂ] (1 : MvPolynomial V ℂ)) := by rw [hpoly]

/-- Multiplying a restricted product column by a polynomial supported at curve class zero
corresponds to multiplying its constant polynomial vector by that polynomial. -/
theorem restrictedProduct_single_scalar_zero_poly
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φH : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (q : MvPolynomial (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    (i j : Fin (L + 1)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let toHC := complexBettiToTauCeti T
    let V := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ) M energy
    let b := (quantumPoincareBasis Y φ).1
    let coeff0 : Cbar →ₗ[ℂ] MvPowerSeries V ℂ :=
      { toFun := fun a => a.coeff 0
        map_add' := fun a b => TauCeti.NovikovSeries.coeff_add a b 0
        map_smul' := fun c a => TauCeti.NovikovSeries.coeff_smul c a 0 }
    let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
    let scalar : Cbar := TauCeti.NovikovSeries.single 0 (coeffToSeries q)
    TensorProduct.map LinearMap.id coeff0
      (restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
        (b i ⊗ₜ[ℂ] scalar) (b j ⊗ₜ[ℂ] (1 : Cbar))) =
      TensorProduct.map LinearMap.id coeffToSeries
        (toHC.symm (toHC (b i) * toHC (b j)) ⊗ₜ[ℂ] q) := by
  classical
  intro T toHC V M energy Cbar b coeff0 coeffToSeries scalar
  letI : Module Cbar ((⨁ n : ℕ, Singular.Cohomology ℂ T n) ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar (⨁ n : ℕ, Singular.Cohomology ℂ T n)).symm.toAddEquiv.module Cbar
  have nat_smul (r s : Cbar) (v : ⨁ n : ℕ, Singular.Cohomology ℂ T n) :
      r • (v ⊗ₜ[ℂ] s) = v ⊗ₜ[ℂ] (r * s) := by
    change (TensorProduct.comm ℂ Cbar (⨁ n : ℕ, Singular.Cohomology ℂ T n))
      (r • (TensorProduct.comm ℂ Cbar (⨁ n : ℕ, Singular.Cohomology ℂ T n)).symm
        (v ⊗ₜ[ℂ] s)) = _
    rw [TensorProduct.comm_symm_tmul]
    have hsm : r • ((s : Cbar) ⊗ₜ[ℂ] v) = (r * s) ⊗ₜ[ℂ] v := by
      rw [TensorProduct.smul_tmul']
      rfl
    rw [hsm, TensorProduct.comm_tmul]
  let xij := toHC.symm (toHC (b i) * toHC (b j))
  let d : Fin (L + 1) → ℂ := fun k =>
    numericalPrimaryCorrelator Y 3 0 ![toHC (b i), toHC (b j), toHC (b k)]
  have hd : ∀ k, d k = (canonicalPoincarePairing Y).1 xij (b k) := fun k =>
    numericalPrimaryCorrelator_basis_eq_pairing Y φ i j k
  let cfun : (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ] Cbar :=
    b.constr ℂ (fun a => b.constr ℂ (fun c => b.constr ℂ
      (fun d => restrictedCorrelatorSeries Y A hA s m φH (b a) (b c) (b d))))
  have hPtmul : restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
        (b i ⊗ₜ[ℂ] (1 : Cbar)) (b j ⊗ₜ[ℂ] (1 : Cbar)) =
      ∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
        (restrictedCorrelatorSeries Y A hA s m φH (b i) (b j) (b k)) := by
    change restrictedFiniteDualProduct b (canonicalPoincarePairing Y).1
        (canonicalPoincarePairing Y).2 cfun
        (b i ⊗ₜ[ℂ] (1 : Cbar)) (b j ⊗ₜ[ℂ] (1 : Cbar)) = _
    rw [restrictedFiniteDualProduct_basis_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [cfun]
  have hscalar_mul : scalar • (b i ⊗ₜ[ℂ] (1 : Cbar)) =
      b i ⊗ₜ[ℂ] scalar := by
    rw [nat_smul, mul_one]
  have hsmulprod : restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
        (b i ⊗ₜ[ℂ] scalar) (b j ⊗ₜ[ℂ] (1 : Cbar)) =
      scalar • restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
        (b i ⊗ₜ[ℂ] (1 : Cbar)) (b j ⊗ₜ[ℂ] (1 : Cbar)) := by
    rw [← hscalar_mul]
    simpa using congrArg
      (fun L => L (b j ⊗ₜ[ℂ] (1 : Cbar)))
      (LinearMap.map_smul
        (restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y))
        scalar (b i ⊗ₜ[ℂ] (1 : Cbar)))
  have hd' : ∀ k, (restrictedCorrelatorSeries Y A hA s m φH (b i) (b j) (b k)).coeff 0 =
      MvPowerSeries.C (d k) := by
    intro k
    exact restrictedCorrelatorSeries_zero_curve Y A hA s m hms φH (b i) (b j) (b k)
  have hpoly : (∑ k : Fin (L + 1),
      ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
        (q * MvPolynomial.C (d k))) =
      xij ⊗ₜ[ℂ] q := by
    have hterm : ∀ k : Fin (L + 1),
        ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
          (q * MvPolynomial.C (d k)) =
        (d k • ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k) ⊗ₜ[ℂ] q := by
      intro k
      have hq : q * MvPolynomial.C (d k) = d k • q := by
        rw [mul_comm, MvPolynomial.smul_eq_C_mul]
      rw [hq]
      exact (TensorProduct.smul_tmul (d k)
        (((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k) q).symm
    simp_rw [hterm]
    rw [← TensorProduct.sum_tmul]
    have hsum_eq :
        (∑ k : Fin (L + 1), d k •
          ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
            (quantumPoincareBasis Y φ).1) k) =
        ∑ k : Fin (L + 1),
          (canonicalPoincarePairing Y).1 xij (b k) •
            ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
              (quantumPoincareBasis Y φ).1) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hd k]
    rw [hsum_eq, quantumPoincareDual_expansion Y φ xij]
  have hseries_calc :
      TensorProduct.map LinearMap.id coeff0
        (scalar • (∑ k : Fin (L + 1),
          ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
            (restrictedCorrelatorSeries Y A hA s m φH (b i) (b j) (b k)))) =
      ∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
        (coeffToSeries q * MvPowerSeries.C (d k)) := by
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nat_smul, TensorProduct.map_tmul, LinearMap.id_apply]
    congr 1
    change (TauCeti.NovikovSeries.single 0 (coeffToSeries q) *
      restrictedCorrelatorSeries Y A hA s m φH (b i) (b j) (b k)).coeff 0 = _
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul, hd' k]
  have hsum_to_x :
      (∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
        (coeffToSeries q * MvPowerSeries.C (d k))) =
      TensorProduct.map LinearMap.id coeffToSeries (xij ⊗ₜ[ℂ] q) := by
    have hCmap : ∀ a : ℂ,
        coeffToSeries (MvPolynomial.C a) = MvPowerSeries.C a := by
      intro a
      change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ))
        (MvPolynomial.C a) = MvPowerSeries.C a
      rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_C]
      rw [MvPowerSeries.map_C, Algebra.algebraMap_self_apply]
    have hcoe_mul : ∀ a b : MvPolynomial V ℂ,
        coeffToSeries (a * b) = coeffToSeries a * coeffToSeries b := by
      intro a b
      change (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)) (a * b) =
        (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)) a *
          (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)) b
      exact map_mul _ a b
    calc
      (∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
          (coeffToSeries q * MvPowerSeries.C (d k)))
          = ∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
              coeffToSeries (q * MvPolynomial.C (d k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            rw [← hCmap (d k), ← hcoe_mul]
      _ = TensorProduct.map LinearMap.id coeffToSeries
            (∑ k : Fin (L + 1), ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
              (q * MvPolynomial.C (d k))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [TensorProduct.map_tmul, LinearMap.id_apply]
      _ = TensorProduct.map LinearMap.id coeffToSeries (xij ⊗ₜ[ℂ] q) := by rw [hpoly]
  calc
    TensorProduct.map LinearMap.id coeff0
        (restrictedProductValue Y A hA s m φH L b (canonicalPoincarePairing Y)
          (b i ⊗ₜ[ℂ] scalar) (b j ⊗ₜ[ℂ] (1 : Cbar)))
        = TensorProduct.map LinearMap.id coeff0
            (scalar • restrictedProductValue Y A hA s m φH L b
              (canonicalPoincarePairing Y) (b i ⊗ₜ[ℂ] (1 : Cbar))
              (b j ⊗ₜ[ℂ] (1 : Cbar))) := by rw [hsmulprod]
    _ = TensorProduct.map LinearMap.id coeff0
          (scalar • (∑ k : Fin (L + 1),
            ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2 (quantumPoincareBasis Y φ).1) k ⊗ₜ[ℂ]
              (restrictedCorrelatorSeries Y A hA s m φH (b i) (b j) (b k)))) := by
          rw [hPtmul]
    _ = _ := hseries_calc
    _ = TensorProduct.map LinearMap.id coeffToSeries (xij ⊗ₜ[ℂ] q) := hsum_to_x

end HodgeAtoms
