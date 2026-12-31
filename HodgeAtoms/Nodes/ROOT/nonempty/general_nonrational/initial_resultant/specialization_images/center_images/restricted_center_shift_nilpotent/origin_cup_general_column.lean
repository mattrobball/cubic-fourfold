module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_main
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.shifted_restriction
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Defs

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Given a zero-curve polynomial expansion `tPoly` of `restrictedEulerClass` in the quantum
Poincaré basis `b`, the restricted Euler operator acts at curve class zero on any vector `z`
by the corresponding polynomial combination of classical cup products with `b i`. -/
theorem originCupGeneralColumn
    (Y : SmoothProjectiveComplexVariety)
    (ample : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hample : IsAmple Y.scheme ample)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (sH m : ℕ) (hms : m ≤ sH)
    (φH : Module.Basis (Fin (sH + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (sH + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (sH + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (high : ∀ i : Fin (sH + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (tPoly : Fin (L + 1) → MvPolynomial (Option {i : Fin (sH + 1) // m < i.val}) ℂ) :
    let b := (quantumPoincareBasis Y φ).1
    let κ := restrictedQuantumEulerOperator Y ample hample sH m hms φH deg hφH hunit hdeg2 high L b
    let T := TopCat.of (ComplexPoint Y.over)
    let V := Option {i : Fin (sH + 1) // m < i.val}
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap ample)
    let X := ⨁ r : ℕ, Singular.Cohomology ℂ T r
    let coeff0 : Cbar →ₗ[ℂ] MvPowerSeries V ℂ :=
      { toFun := fun a => a.coeff 0
        map_add' := fun a b => TauCeti.NovikovSeries.coeff_add a b 0
        map_smul' := fun c a => TauCeti.NovikovSeries.coeff_smul c a 0 }
    let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
    let toHC := complexBettiToTauCeti T
    let xij : X → X → X := fun z w => toHC.symm (toHC z * toHC w)
    restrictedEulerClass Y ample sH m φH deg =
        ∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
          (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i))) →
    ∀ z : X,
      TensorProduct.map LinearMap.id coeff0 (κ (z ⊗ₜ[ℂ] (1 : Cbar))) =
        TensorProduct.map LinearMap.id coeffToSeries
          (∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] tPoly i) := by
  classical
  intro b κ T V Cbar X coeff0 coeffToSeries toHC xij hEdecomp z
  let : Module Cbar (X ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.module Cbar
  have nat_smul (r s : Cbar) (v : X) : r • (v ⊗ₜ[ℂ] s) = v ⊗ₜ[ℂ] (r * s) := by
    change (TensorProduct.comm ℂ Cbar X)
      (r • (TensorProduct.comm ℂ Cbar X).symm (v ⊗ₜ[ℂ] s)) = _
    rw [TensorProduct.comm_symm_tmul]
    have hsm : r • ((s : Cbar) ⊗ₜ[ℂ] v) = (r * s) ⊗ₜ[ℂ] v := by
      rw [TensorProduct.smul_tmul']
      rfl
    rw [hsm, TensorProduct.comm_tmul]
  have hκ_basis (j : Fin (L + 1)) :
      TensorProduct.map LinearMap.id coeff0 (κ (b j ⊗ₜ[ℂ] (1 : Cbar))) =
        TensorProduct.map LinearMap.id coeffToSeries
          (∑ i : Fin (L + 1), xij (b i) (b j) ⊗ₜ[ℂ] tPoly i) := by
    have hκ_apply : κ (b j ⊗ₜ[ℂ] (1 : Cbar)) =
        restrictedProductValue Y ample hample sH m φH L b (canonicalPoincarePairing Y)
          (restrictedEulerClass Y ample sH m φH deg) (b j ⊗ₜ[ℂ] (1 : Cbar)) := rfl
    rw [hκ_apply, hEdecomp]
    calc
      TensorProduct.map LinearMap.id coeff0
          (restrictedProductValue Y ample hample sH m φH L b (canonicalPoincarePairing Y)
            (∑ i : Fin (L + 1), b i ⊗ₜ[ℂ]
              (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i))))
            (b j ⊗ₜ[ℂ] (1 : Cbar))) =
          TensorProduct.map LinearMap.id coeff0
            (∑ i : Fin (L + 1),
              restrictedProductValue Y ample hample sH m φH L b
                (canonicalPoincarePairing Y)
                (b i ⊗ₜ[ℂ]
                  (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i))))
                (b j ⊗ₜ[ℂ] (1 : Cbar))) := by
            congr 2
            rw [map_sum]
            simp only [LinearMap.sum_apply]
      _ = ∑ i : Fin (L + 1), TensorProduct.map LinearMap.id coeff0
            (restrictedProductValue Y ample hample sH m φH L b
              (canonicalPoincarePairing Y)
              (b i ⊗ₜ[ℂ]
                (TauCeti.NovikovSeries.single 0 (coeffToSeries (tPoly i))))
              (b j ⊗ₜ[ℂ] (1 : Cbar))) := by
            rw [map_sum]
      _ = ∑ i : Fin (L + 1), TensorProduct.map LinearMap.id coeffToSeries
            (xij (b i) (b j) ⊗ₜ[ℂ] tPoly i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact restrictedProduct_single_scalar_zero_poly Y ample hample sH m hms φH L φ
              (tPoly i) i j
      _ = TensorProduct.map LinearMap.id coeffToSeries
            (∑ i : Fin (L + 1), xij (b i) (b j) ⊗ₜ[ℂ] tPoly i) := by
            rw [map_sum]
  have hsingle_algebraMap (r : ℂ) (P : X ⊗[ℂ] Cbar) :
      TensorProduct.map LinearMap.id coeff0
          (algebraMap ℂ Cbar r • P) =
        r • TensorProduct.map LinearMap.id coeff0 P := by
    induction P using TensorProduct.inductionOn with
    | tmul x c =>
        rw [nat_smul, TensorProduct.map_tmul, LinearMap.id_apply]
        have hscal : coeff0 (algebraMap ℂ Cbar r * c) = r • coeff0 c := by
          change (algebraMap ℂ Cbar r * c).coeff 0 = r • c.coeff 0
          rw [show algebraMap ℂ Cbar r =
              TauCeti.NovikovSeries.single 0 (MvPowerSeries.C r) by
            rw [TauCeti.NovikovSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
              Algebra.algebraMap_self_apply]]
          rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
            Algebra.smul_def, MvPowerSeries.algebraMap_apply]
          simp
        rw [hscal]
        exact TensorProduct.tmul_smul r x (coeff0 c)
    | add x y hx hy =>
        rw [smul_add, map_add, map_add, hx, hy, smul_add]
  let r : Fin (L + 1) → ℂ := fun i => b.repr z i
  have hz : z = ∑ i : Fin (L + 1), r i • b i := (b.sum_repr z).symm
  have hxsum : ∀ i : Fin (L + 1), xij (b i) z =
      ∑ j : Fin (L + 1), r j • xij (b i) (b j) := by
    intro i
    rw [hz]
    simp only [xij, map_sum, map_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (toHC.symm).map_smul (r j) (toHC (b i) * toHC (b j))]
    congr 1
    simp only [Algebra.smul_def]
    rw [← mul_assoc, ← Algebra.commutes (r j) (toHC (b i)), mul_assoc]
  have hκlin : κ (z ⊗ₜ[ℂ] (1 : Cbar)) =
      ∑ i : Fin (L + 1), algebraMap ℂ Cbar (r i) •
        κ (b i ⊗ₜ[ℂ] (1 : Cbar)) := by
    rw [hz, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : (r i • b i) ⊗ₜ[ℂ] (1 : Cbar) =
        algebraMap ℂ Cbar (r i) • (b i ⊗ₜ[ℂ] (1 : Cbar)) := by
      calc
        (r i • b i) ⊗ₜ[ℂ] (1 : Cbar)
            = b i ⊗ₜ[ℂ] (r i • (1 : Cbar)) := TensorProduct.smul_tmul (r i) (b i) (1 : Cbar)
        _ = b i ⊗ₜ[ℂ] algebraMap ℂ Cbar (r i) := by rw [Algebra.algebraMap_eq_smul_one]
        _ = b i ⊗ₜ[ℂ] (algebraMap ℂ Cbar (r i) * 1) := by rw [mul_one]
        _ = algebraMap ℂ Cbar (r i) • (b i ⊗ₜ[ℂ] (1 : Cbar)) :=
              (nat_smul (algebraMap ℂ Cbar (r i)) (1 : Cbar) (b i)).symm
    rw [hbi]
    exact LinearMap.map_smul κ (algebraMap ℂ Cbar (r i)) (b i ⊗ₜ[ℂ] (1 : Cbar))
  calc
    TensorProduct.map LinearMap.id coeff0 (κ (z ⊗ₜ[ℂ] (1 : Cbar)))
        = TensorProduct.map LinearMap.id coeff0
            (∑ i : Fin (L + 1), algebraMap ℂ Cbar (r i) •
              κ (b i ⊗ₜ[ℂ] (1 : Cbar))) := by rw [hκlin]
    _ = ∑ i : Fin (L + 1), TensorProduct.map LinearMap.id coeff0
          (algebraMap ℂ Cbar (r i) • κ (b i ⊗ₜ[ℂ] (1 : Cbar))) := by
          rw [map_sum]
    _ = ∑ i : Fin (L + 1), r i •
          TensorProduct.map LinearMap.id coeff0
            (κ (b i ⊗ₜ[ℂ] (1 : Cbar))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact hsingle_algebraMap (r i) _
    _ = ∑ i : Fin (L + 1), r i •
          TensorProduct.map LinearMap.id coeffToSeries
            (∑ m : Fin (L + 1), xij (b m) (b i) ⊗ₜ[ℂ] tPoly m) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hκ_basis i]
    _ = TensorProduct.map LinearMap.id coeffToSeries
          (∑ m : Fin (L + 1), xij (b m) z ⊗ₜ[ℂ] tPoly m) := by
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
          trans ∑ i : Fin (L + 1), ∑ m : Fin (L + 1),
            r i • (xij (b m) (b i) ⊗ₜ[ℂ] coeffToSeries (tPoly m))
          · refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.smul_sum
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          calc
            ∑ i : Fin (L + 1), r i •
                (xij (b m) (b i) ⊗ₜ[ℂ] coeffToSeries (tPoly m))
                = ∑ i : Fin (L + 1),
                    (r i • xij (b m) (b i)) ⊗ₜ[ℂ] coeffToSeries (tPoly m) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [TensorProduct.smul_tmul']
            _ = (∑ i : Fin (L + 1), r i • xij (b m) (b i)) ⊗ₜ[ℂ]
                  coeffToSeries (tPoly m) := by
                  rw [TensorProduct.sum_tmul]
            _ = xij (b m) z ⊗ₜ[ℂ] coeffToSeries (tPoly m) := by
                  rw [← hxsum m]

/-- If an ambient matrix `cup` over a field extension `K / k` has nilpotent shift `cup - c • 1`,
and on the base change of a subspace `S` with `k`-basis `w` its columns are given by `P`,
then `P - c • 1` is nilpotent. -/
theorem isNilpotent_of_baseChange_columns
    {k K X I J : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup X] [Module k X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (cup : Matrix I I K) (c : K) (hcup : IsNilpotent (cup - c • 1))
    (b : Module.Basis I k X) (S : Submodule k X) (w : Module.Basis J k S)
    (P : Matrix J J K)
    (hcol : ∀ t : J,
      Matrix.toLin (Algebra.TensorProduct.basis K b)
        (Algebra.TensorProduct.basis K b) cup ((1 : K) ⊗ₜ[k] (w t : X)) =
      ∑ l : J, P l t ⊗ₜ[k] (w l : X)) :
    IsNilpotent (P - c • 1) := by
  have : Module.Free k K := Module.Free.of_divisionRing k K
  have : Module.Flat k K := Module.Flat.of_free
  have hinj : Function.Injective (S.subtype.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap S.subtype S.injective_subtype
  let eW : (K ⊗[k] S) ≃ₗ[K] S.baseChange K :=
    LinearEquiv.ofBijective (S.subtype.baseChange K).rangeRestrict
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  let u : Module.Basis J K (S.baseChange K) := (Algebra.TensorProduct.basis K w).map eW
  have hu : ∀ t : J, (u t : K ⊗[k] X) = (1 : K) ⊗ₜ[k] (w t : X) := by
    intro t
    change (S.subtype.baseChange K) (Algebra.TensorProduct.basis K w t) = _
    rw [Algebra.TensorProduct.basis_apply]
    rfl
  have hcol' : ∀ t : J,
      Matrix.toLin (Algebra.TensorProduct.basis K b)
        (Algebra.TensorProduct.basis K b) (cup.map (RingHom.id K)) (u t : K ⊗[k] X) =
      ∑ l : J, P l t • (u l : K ⊗[k] X) := by
    intro t
    have hmap : cup.map (RingHom.id K) = cup := by
      ext i j
      rfl
    rw [hmap, hu t, hcol t]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hu l, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (shiftedRestrictionOfBasisColumns (RingHom.id K) cup c hcup
    (Algebra.TensorProduct.basis K b) (S.baseChange K) u P hcol').1

end HodgeAtoms
