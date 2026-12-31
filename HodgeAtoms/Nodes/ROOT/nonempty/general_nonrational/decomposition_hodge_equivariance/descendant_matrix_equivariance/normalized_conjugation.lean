module

public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import TauCeti.Algebra.Ring.Invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.constant_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public section
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A conjugation law under loop substitution descends to the matrix
normalized on the left by its value at the origin. -/
theorem loopBulkSubstitution_normalized_conjugation
    {D K J : Type} [Fintype J] [DecidableEq J] [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (T Ti M : Matrix J J (𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))) :
    let A := LaurentSeries (LaurentPolynomial ℂ)
    let origin (a : 𝒮(p, e, A)) : 𝒮(p, e, A) := NovikovSeries.single (0 : D)
      (SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
    let B := M.map origin
    let N := Ring.inverse B * M
    T.map origin = T → Ti.map origin = Ti → Ti * T = 1 →
    IsUnit B → (∀ i j, IsLoopBulkSubstitution p e u (M i j) ((T * M * Ti) i j)) →
    ∀ i j, IsLoopBulkSubstitution p e u (N i j) ((T * N * Ti) i j) := by
  classical
  intro A origin B N hT hTi hi hB hs
  have h0 : origin 0 = 0 := by
    simp only [origin, NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero,
      map_zero, NovikovSeries.single_zero]
  have h1 : origin 1 = 1 := by
    simp only [origin, NovikovSeries.coeff_one, ite_true, SuperMvPowerSeries.coeff_one,
      map_one, NovikovSeries.single_zero_one]
  have hadd : ∀ x y, origin (x + y) = origin x + origin y := by
    intro x y
    simp only [origin, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      map_add, NovikovSeries.single_add]
  have hmul : ∀ x y, origin (x * y) = origin x * origin y := by
    intro a b
    have h0mul : ((a * b).coeff 0).coeff 0 = (a.coeff 0).coeff 0 * (b.coeff 0).coeff 0 := by
      rw [novikovSuper_coeff_zero_mul hp a b, superCoeff_mul _ _ (oddSquarefree_zero p)]
      have hanti : Finset.HasAntidiagonal.antidiagonal (0 : K →₀ ℕ) = {(0, 0)} := by
        ext q
        simp [Prod.ext_iff]
      rw [hanti, Finset.sum_singleton]
      have hk0 : koszulExponent p 0 0 = 0 := by
        rw [TauCeti.koszulExponent_apply]
        simp
      rw [hk0, pow_zero, one_smul]
    simp only [origin, h0mul, map_mul, NovikovSeries.single_mul_single, zero_add]
  have hmap := originMatrix_map_mul (J := J) p e origin h0 hadd hmul
  have ho : (T * M * Ti).map origin = B := by
    refine Matrix.ext fun i j => ?_
    change origin ((T * M * Ti) i j) = origin (M i j)
    unfold origin
    rw [loopBulkSubstitution_origin p e hp u hu _ _ (hs i j)]
  rw [hmap, hmap, hT, hTi] at ho
  have hcomm : Commute T B := by
    change T * B * Ti = B at ho
    have ht := congrArg (fun x => x * T) ho
    change T * B * Ti * T = B * T at ht
    rwa [mul_assoc, hi, mul_one] at ht
  have hiB : (Ring.inverse B).map origin = Ring.inverse B := by
    have hb : B.map origin = B := by
      refine Matrix.ext fun i j => ?_
      simp only [B, Matrix.map_apply, origin, NovikovSeries.coeff_single_same,
        SuperMvPowerSeries.coeff_zero_C]
    rw [originMatrix_map_inverse p e origin h0 hadd hmul h1 B hB, hb]
  have he : T * N * Ti = Ring.inverse B * (T * M * Ti) := by
    unfold N
    rw [← mul_assoc, hcomm.ringInverse_right.eq]
    simp only [mul_assoc]
  rw [he]
  exact loopBulkSubstitution_const_mul_of_map_origin p e hp hfin u hu _ _ _ hiB hs

end HodgeAtoms
