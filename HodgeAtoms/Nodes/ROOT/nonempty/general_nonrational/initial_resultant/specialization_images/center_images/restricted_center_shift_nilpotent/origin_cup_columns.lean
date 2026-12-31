module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.euler_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.restricted_series_weighted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_bulk_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_correlator_zero_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.cup_dual_contraction
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Data.Finsupp.Interval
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

/-- Scalar multiplication in the native `R`-module structure on `V ⊗[K] R` multiplies the
second tensor factor. -/
theorem native_smul_tmul {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] (r s : R) (v : V) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    r • (v ⊗ₜ[K] s) = v ⊗ₜ[K] (r * s) := by
  letI : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  change (TensorProduct.comm K R V)
    (r • (TensorProduct.comm K R V).symm (v ⊗ₜ[K] s)) = _
  rw [TensorProduct.comm_symm_tmul]
  have hsmul : r • ((s : R) ⊗ₜ[K] v) = (r * s) ⊗ₜ[K] v := by
    rw [TensorProduct.smul_tmul']
    rfl
  rw [hsmul, TensorProduct.comm_tmul]

/-- Dual expansion in the quantum Poincaré basis: every vector is the sum of the pairings with
its basis vectors times the dual basis. -/
theorem quantumPoincareDual_expansion
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (v : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    ∑ k : Fin (L + 1),
      (canonicalPoincarePairing Y).1 v ((quantumPoincareBasis Y φ).1 k) •
        ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
          (quantumPoincareBasis Y φ).1 k) = v := by
  classical
  have horth : ∀ i j, (canonicalPoincarePairing Y).1
      (((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
          (quantumPoincareBasis Y φ).1) i) ((quantumPoincareBasis Y φ).1 j) =
        if i = j then 1 else 0 := by
    intro i j
    have h := LinearMap.BilinForm.apply_dualBasis_left (canonicalPoincarePairing Y).2
      (quantumPoincareBasis Y φ).1 i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl] at h ⊢
      exact h
    · have hji : j ≠ i := fun he => hij he.symm
      rw [if_neg hij]
      rw [if_neg hji] at h
      exact h
  haveI : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  have hcard : Fintype.card (Fin (L + 1)) = Module.finrank ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    (Module.finrank_eq_card_basis (quantumPoincareBasis Y φ).1).symm
  exact ((canonicalPoincarePairing Y).2.eq_sum_apply_smul
    (fun i j => horth i j) hcard v).symm

/-- Coefficient of curve class zero of the restricted product on a pair of full cohomology
basis vectors, in the restricted coefficient ring: it is the sum over the dual basis of the
constant three-point numerical correlators. -/
theorem restrictedProduct_basis_zero_curve_coeff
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
    let coeff0 : Cbar →ₗ[ℂ] MvPowerSeries V ℂ :=
      { toFun := fun a => a.coeff 0
        map_add' := fun a b => TauCeti.NovikovSeries.coeff_add a b 0
        map_smul' := fun c a => TauCeti.NovikovSeries.coeff_smul c a 0 }
    TensorProduct.map LinearMap.id coeff0
      (restrictedProductValue Y A hA s m φH L (quantumPoincareBasis Y φ).1
        (canonicalPoincarePairing Y)
        ((quantumPoincareBasis Y φ).1 i ⊗ₜ[ℂ] (1 : Cbar))
        ((quantumPoincareBasis Y φ).1 j ⊗ₜ[ℂ] (1 : Cbar))) =
      ∑ k : Fin (L + 1),
        ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
          (quantumPoincareBasis Y φ).1 k) ⊗ₜ[ℂ]
        (MvPowerSeries.C (numericalPrimaryCorrelator Y 3 0
          ![toHC ((quantumPoincareBasis Y φ).1 i),
            toHC ((quantumPoincareBasis Y φ).1 j),
            toHC ((quantumPoincareBasis Y φ).1 k)])) := by
  classical
  intro T toHC V M energy Cbar coeff0
  haveI : FiniteDimensional ℂ (⨁ n : ℕ, Singular.Cohomology ℂ T n) :=
    Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  let c : (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ] Cbar :=
    (quantumPoincareBasis Y φ).1.constr ℂ
      (fun a => (quantumPoincareBasis Y φ).1.constr ℂ
        (fun c => (quantumPoincareBasis Y φ).1.constr ℂ
          (fun d => restrictedCorrelatorSeries Y A hA s m φH
            ((quantumPoincareBasis Y φ).1 a)
            ((quantumPoincareBasis Y φ).1 c)
            ((quantumPoincareBasis Y φ).1 d))))
  have hc : ∀ k, c ((quantumPoincareBasis Y φ).1 i)
      ((quantumPoincareBasis Y φ).1 j) ((quantumPoincareBasis Y φ).1 k) =
      restrictedCorrelatorSeries Y A hA s m φH
        ((quantumPoincareBasis Y φ).1 i)
        ((quantumPoincareBasis Y φ).1 j)
        ((quantumPoincareBasis Y φ).1 k) := by
    intro k
    simp [c]
  rw [show restrictedProductValue Y A hA s m φH L (quantumPoincareBasis Y φ).1
      (canonicalPoincarePairing Y)
      ((quantumPoincareBasis Y φ).1 i ⊗ₜ[ℂ] (1 : Cbar))
      ((quantumPoincareBasis Y φ).1 j ⊗ₜ[ℂ] (1 : Cbar)) =
    ∑ k : Fin (L + 1),
      ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
        (quantumPoincareBasis Y φ).1 k) ⊗ₜ[ℂ]
        (c ((quantumPoincareBasis Y φ).1 i)
          ((quantumPoincareBasis Y φ).1 j)
          ((quantumPoincareBasis Y φ).1 k)) from by
    change restrictedFiniteDualProduct (quantumPoincareBasis Y φ).1
      (canonicalPoincarePairing Y).1 (canonicalPoincarePairing Y).2 c
      ((quantumPoincareBasis Y φ).1 i ⊗ₜ[ℂ] (1 : Cbar))
      ((quantumPoincareBasis Y φ).1 j ⊗ₜ[ℂ] (1 : Cbar)) = _
    rw [restrictedFiniteDualProduct_basis_tmul]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [hc k]
  change ((canonicalPoincarePairing Y).1.dualBasis (canonicalPoincarePairing Y).2
        (quantumPoincareBasis Y φ).1 k) ⊗ₜ[ℂ]
      (restrictedCorrelatorSeries Y A hA s m φH
        ((quantumPoincareBasis Y φ).1 i)
        ((quantumPoincareBasis Y φ).1 j)
        ((quantumPoincareBasis Y φ).1 k)).coeff 0 = _
  rw [restrictedCorrelatorSeries_zero_curve Y A hA s m hms φH
    ((quantumPoincareBasis Y φ).1 i)
    ((quantumPoincareBasis Y φ).1 j)
    ((quantumPoincareBasis Y φ).1 k)]

/-- The three-point numerical primary correlator at curve class zero in the quantum Poincaré
basis equals the canonical Poincaré pairing of the cup product with the basis class. -/
theorem numericalPrimaryCorrelator_basis_eq_pairing
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (i j k : Fin (L + 1)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let toHC := complexBettiToTauCeti T
    let b := (quantumPoincareBasis Y φ).1
    numericalPrimaryCorrelator Y 3 0
        ![toHC (b i), toHC (b j), toHC (b k)] =
      (canonicalPoincarePairing Y).1
        (toHC.symm (toHC (b i) * toHC (b j))) (b k) := by
  classical
  intro T toHC b
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap)
  have h1 := (degree_zero_primary_correlators Y N).1
    (toHC (b i)) (toHC (b j)) (toHC (b k))
  have h2 := canonicalPoincarePairing_apply Y
    (toHC.symm (toHC (b i) * toHC (b j))) (b k)
  rw [h1, h2]
  congr 1
  rw [LinearEquiv.apply_symm_apply]
  rfl

end HodgeAtoms
