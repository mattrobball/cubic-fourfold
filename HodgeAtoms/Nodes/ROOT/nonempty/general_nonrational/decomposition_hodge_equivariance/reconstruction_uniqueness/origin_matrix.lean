module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "LoopSeries[" parity "," energy "]" =>
  NovikovSeries (SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ energy

/-- A function preserving zero and one takes the identity matrix to the identity matrix. -/
theorem originMatrix_map_one {D J K A : Type} [AddCommMonoid D] [LinearOrder K]
    [Fintype J] [DecidableEq J] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (f : 𝒮(p, e, A) → 𝒮(p, e, A)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (1 : Matrix J J 𝒮(p, e, A)).map f = 1 :=
  Matrix.map_one f hf0 hf1

/-- A function intertwining addition and multiplication takes a matrix product to the product
of the images. -/
theorem originMatrix_map_mul {D J K A : Type} [AddCommMonoid D] [LinearOrder K]
    [Fintype J] [DecidableEq J] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (f : 𝒮(p, e, A) → 𝒮(p, e, A)) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfm : ∀ a b, f (a * b) = f a * f b)
    (M₁ M₂ : Matrix J J 𝒮(p, e, A)) :
    (M₁ * M₂).map f = M₁.map f * M₂.map f := by
  have hsum : ∀ (s : Finset J) (g : J → 𝒮(p, e, A)),
      f (∑ k ∈ s, g k) = ∑ k ∈ s, f (g k) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using hf0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hfadd, ih]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply,
    hsum Finset.univ (fun k => M₁ i k * M₂ k j),
    Finset.sum_congr rfl (fun k _ => hfm _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply]

/-- A function intertwining addition and multiplication takes a unit matrix to a unit matrix. -/
theorem originMatrix_map_unit {D J K A : Type} [AddCommMonoid D] [LinearOrder K]
    [Fintype J] [DecidableEq J] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (f : 𝒮(p, e, A) → 𝒮(p, e, A)) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfm : ∀ a b, f (a * b) = f a * f b)
    (hf1 : f 1 = 1)
    (M : Matrix J J 𝒮(p, e, A)) (hM : IsUnit M) :
    IsUnit (M.map f) := by
  obtain ⟨v, hv1, hv2⟩ := isUnit_iff_exists.mp hM
  exact isUnit_iff_exists.mpr ⟨v.map f,
    by rw [← originMatrix_map_mul p e f hf0 hfadd hfm M v, hv1,
      originMatrix_map_one p e f hf0 hf1],
    by rw [← originMatrix_map_mul p e f hf0 hfadd hfm v M, hv2,
      originMatrix_map_one p e f hf0 hf1]⟩

/-- A function preserving zero, one, addition and multiplication commutes with matrix
inverses of unit matrices. -/
theorem originMatrix_map_inverse {D J K A : Type} [AddCommMonoid D] [LinearOrder K]
    [Fintype J] [DecidableEq J] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (f : 𝒮(p, e, A) → 𝒮(p, e, A)) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfm : ∀ a b, f (a * b) = f a * f b)
    (hf1 : f 1 = 1)
    (M : Matrix J J 𝒮(p, e, A)) (hM : IsUnit M) :
    (Ring.inverse M).map f = Ring.inverse (M.map f) := by
  have hUnit : IsUnit (M.map f) := originMatrix_map_unit p e f hf0 hfadd hfm hf1 M hM
  have hmul : (Ring.inverse M).map f * M.map f = 1 := by
    rw [← originMatrix_map_mul p e f hf0 hfadd hfm (Ring.inverse M) M,
      Ring.inverse_mul_cancel M hM, originMatrix_map_one p e f hf0 hf1]
  calc (Ring.inverse M).map f
      = (Ring.inverse M).map f * (M.map f * Ring.inverse (M.map f)) := by
        rw [Ring.mul_inverse_cancel (M.map f) hUnit, mul_one]
    _ = ((Ring.inverse M).map f * M.map f) * Ring.inverse (M.map f) := by rw [mul_assoc]
    _ = Ring.inverse (M.map f) := by rw [hmul, one_mul]

/-- If `f` fixes itself pointwise, the inverse of the image of a square matrix times the
matrix has image one. -/
theorem originMatrix_invMul_map_eq_one {D J K A : Type} [AddCommMonoid D] [LinearOrder K]
    [Fintype J] [DecidableEq J] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (f : 𝒮(p, e, A) → 𝒮(p, e, A)) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfm : ∀ a b, f (a * b) = f a * f b)
    (hf1 : f 1 = 1) (hfid : ∀ a, f (f a) = f a)
    (T : Matrix J J 𝒮(p, e, A))
    (hT : IsUnit (T.map f)) :
    (Ring.inverse (T.map f) * T).map f = 1 := by
  have hfidem : (T.map f).map f = T.map f := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.map_apply]
    exact hfid (T i j)
  have h1 : (Ring.inverse (T.map f) * T).map f =
      (Ring.inverse (T.map f)).map f * T.map f :=
    originMatrix_map_mul p e f hf0 hfadd hfm _ _
  have h2 : (Ring.inverse (T.map f)).map f = Ring.inverse (T.map f) := by
    have h3 := originMatrix_map_inverse p e f hf0 hfadd hfm hf1 (T.map f) hT
    rw [hfidem] at h3
    exact h3
  rw [h1, h2, Ring.inverse_mul_cancel (T.map f) hT]

/-- If a square matrix over the completed Novikov ring has no positive loop coefficients, its
image under a coefficient function is a unit, the inverse of that image has no
positive loop coefficients at the origin, and the function kills all coefficients off the
origin and fixes itself pointwise, then the inverse of the image times the matrix has no
positive loop coefficients. -/
theorem originMatrix_invMul_neg
    {D J K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype J] [DecidableEq J]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (f : LoopSeries[p, e] → LoopSeries[p, e]) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfm : ∀ a b, f (a * b) = f a * f b)
    (hf1 : f 1 = 1) (hfid : ∀ a, f (f a) = f a)
    (hf00 : ∀ (a : LoopSeries[p, e]) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      d ≠ 0 ∨ m ≠ 0 →
      ((((f a).coeff d).coeff m).coeff k).coeff z = 0)
    (M : Matrix J J (LoopSeries[p, e])) :
    let coef (a : LoopSeries[p, e]) (d : D) (m : K →₀ ℕ) (k z : ℤ) :=
      (((a.coeff d).coeff m).coeff k).coeff z
    (∀ i j d m k z, 0 < z → coef (M i j) d m k z = 0) →
    IsUnit (M.map f) →
    (∀ i j k z, 0 < z →
      ((((Ring.inverse (M.map f) i j).coeff 0).coeff 0).coeff k).coeff z = 0) →
    ∀ i j d m k z, 0 < z →
      (((((Ring.inverse (M.map f) * M) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
  intro coef hMneg hUnit hInv0
  have hfidem : (M.map f).map f = M.map f := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.map_apply]
    exact hfid (M i j)
  let X : Matrix J J (LoopSeries[p, e]) := Ring.inverse (M.map f)
  have hInvFixed : X.map f = X := by
    have h1 := originMatrix_map_inverse p e f hf0 hfadd hfm hf1 (M.map f) hUnit
    rw [hfidem] at h1
    exact h1
  have hInvEntry : ∀ i j, f (X i j) = X i j := by
    intro i j
    have hEntry := congrArg (fun Z : Matrix J J (LoopSeries[p, e]) => Z i j) hInvFixed
    simpa [Matrix.map_apply] using hEntry
  have hXneg : ∀ i j d m k z, ¬ (z ≤ 0) →
      ((((X i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    classical
    have hzpos : 0 < z := lt_of_not_ge hz
    by_cases hd : d = 0
    · subst hd
      by_cases hm : m = 0
      · subst hm
        exact hInv0 i j k z hzpos
      · have hZero : ((((f (X i j)).coeff 0).coeff m).coeff k).coeff z = 0 :=
          hf00 (X i j) 0 m k z (Or.inr hm)
        rwa [hInvEntry i j] at hZero
    · have hZero : ((((f (X i j)).coeff d).coeff m).coeff k).coeff z = 0 :=
        hf00 (X i j) d m k z (Or.inl hd)
      rwa [hInvEntry i j] at hZero
  have hprod := loopSupport_matrix_mul p e (P := fun z : ℤ => z ≤ 0)
    (Q := fun z : ℤ => z ≤ 0) (R := fun z : ℤ => z ≤ 0)
    (fun a b ha hb => add_nonpos ha hb) X M hXneg
    (fun i j d m k z hz => hMneg i j d m k z (lt_of_not_ge hz))
  intro i j d m k z hz
  exact hprod i j d m k z (not_le.mpr hz)


end HodgeAtoms
