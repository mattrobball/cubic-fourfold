module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular

public noncomputable section

open TauCeti
open scoped Classical BigOperators

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

set_option quotPrecheck false

/-- The origin projection on the completed signed bulk ring kills terms with nonzero Novikov
class or positive bulk degree, fixes itself, and preserves zero, one, addition and
multiplication. -/
theorem origin_map_facts
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d : D, d ≠ 0 → 0 < e d) :
    let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id
        (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    origin 0 = 0 ∧ origin 1 = 1 ∧
      (∀ a b : R, origin (a + b) = origin a + origin b) ∧
      (∀ a b : R, origin (a * b) = origin a * origin b) ∧
      (∀ a : R, origin (origin a) = origin a) ∧
      (∀ (a : R) (d : D) (m : K →₀ ℕ) (k z : ℤ),
        d ≠ 0 ∨ m ≠ 0 → coef (origin a) d m k z = 0) := by
  classical
  intro R origin coef
  have hOr0 : origin (0 : R) = 0 := by
    show TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (((0 : R).coeff 0).coeff 0)) = 0
    rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      map_zero, TauCeti.NovikovSeries.single_zero]
  have ho_one : origin (1 : R) = 1 := by
    refine TauCeti.NovikovSeries.ext fun d =>
      TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    show ((TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (((1 : R).coeff 0).coeff 0))).coeff d).coeff m
      = ((1 : R).coeff d).coeff m
    rw [TauCeti.NovikovSeries.coeff_one, ite_eq_left rfl,
      TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_one,
        ite_eq_left rfl, TauCeti.SuperMvPowerSeries.coeff_C,
        TauCeti.SuperMvPowerSeries.coeff_one]
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd, TauCeti.NovikovSeries.coeff_one,
        ite_eq_right hd]
  have ho_add : ∀ a b : R, origin (a + b) = origin a + origin b := by
    intro a b
    refine TauCeti.NovikovSeries.ext fun d =>
      TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    have ho : ∀ c : R, origin c =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ ((c.coeff 0).coeff 0)) := fun _ => rfl
    rw [ho, ho, ho, TauCeti.NovikovSeries.coeff_add,
      TauCeti.SuperMvPowerSeries.coeff_add,
      TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C,
        TauCeti.SuperMvPowerSeries.coeff_C, TauCeti.SuperMvPowerSeries.coeff_C]
      split_ifs <;> simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.SuperMvPowerSeries.coeff_zero, add_zero]
  have ho_mul : ∀ a b : R, origin (a * b) = origin a * origin b := by
    intro a b
    refine TauCeti.NovikovSeries.ext fun d =>
      TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    have h0mul : ((a * b).coeff 0).coeff 0 = (a.coeff 0).coeff 0 * (b.coeff 0).coeff 0 := by
      rw [HodgeAtoms.novikovSuper_coeff_zero_mul hp a b,
        HodgeAtoms.superCoeff_mul _ _ (TauCeti.oddSquarefree_zero p)]
      simp
    have ho : ∀ c : R, origin c =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ ((c.coeff 0).coeff 0)) := fun _ => rfl
    rw [ho, ho, ho, h0mul, TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_C, TauCeti.SuperMvPowerSeries.coeff_C]
      split_ifs <;> simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.SuperMvPowerSeries.coeff_zero, mul_zero]
  have ho_idem : ∀ a : R, origin (origin a) = origin a := by
    intro a
    have hA : ∀ b : R, origin b =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ ((b.coeff 0).coeff 0)) := fun _ => rfl
    rw [hA, hA, TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hfo : ∀ (a : R) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      d ≠ 0 ∨ m ≠ 0 → coef (origin a) d m k z = 0 := by
    intro a d m k z h
    dsimp only [coef]
    rw [show origin a = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0)) from rfl]
    by_cases hd : d = 0
    · subst hd
      have hm : m ≠ 0 := h.resolve_left (not_not.mpr rfl)
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C,
        ite_eq_right hm]
      simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      simp
  exact ⟨hOr0, ho_one, ho_add, ho_mul, ho_idem, hfo⟩

/-- A constant matrix at the origin commutes with the image of a matrix whose Euler defect at
the origin vanishes. -/
theorem origin_commute_constant
    {D K J : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    [Fintype J] [DecidableEq J]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d : D, d ≠ 0 → 0 < e d) :
    let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id
        (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let constA (A : Matrix J J (LaurentSeries (LaurentPolynomial ℂ))) : Matrix J J R :=
      Matrix.of fun a b => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (A a b))
    ∀ (A : Matrix J J (LaurentSeries (LaurentPolynomial ℂ)))
      (Θ C C' : Matrix J J R),
      (∀ i j, ((C i j).coeff 0).coeff 0 = 0) →
      (∀ i j, ((C' i j).coeff 0).coeff 0 = 0) →
      (∀ i j k z, coef ((Θ * (constA A + C') - (constA A + C) * Θ) i j) 0 0 k z = 0) →
      constA A * Θ.map origin = Θ.map origin * constA A := by
  classical
  intro R origin coef constA A Θ C C' hC hC' h
  obtain ⟨hOr0, ho_one, ho_add, ho_mul, ho_idem, hfo⟩ := origin_map_facts p e hp
  let emb (x : LaurentSeries (LaurentPolynomial ℂ)) : R :=
    TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _ x)
  have hzero (E : Matrix J J R)
      (hE : ∀ i j, ((E i j).coeff 0).coeff 0 = 0)
      (B : Matrix J J (LaurentSeries (LaurentPolynomial ℂ))) :
      (constA B + E).map origin = constA B := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.add_apply]
    change origin (emb (B i j) + E i j) = emb (B i j)
    have hx : ((emb (B i j) + E i j).coeff 0).coeff 0 = B i j := by
      rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
        hE i j, add_zero]
      show (((TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (B i j)) : R).coeff 0).coeff 0) = B i j
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
    exact congrArg emb hx
  have h1 : (Θ * (constA A + C')).map origin = ((constA A + C) * Θ).map origin := by
    refine Matrix.ext fun i j => congrArg emb ?_
    refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
    have hh := h i j k z
    have hs : coef ((Θ * (constA A + C')) i j - ((constA A + C) * Θ) i j) 0 0 k z = 0 := hh
    have hs' : (((((Θ * (constA A + C')) i j).coeff 0).coeff 0 -
        ((((constA A + C) * Θ) i j).coeff 0).coeff 0).coeff k).coeff z = 0 := by
      rw [← TauCeti.SuperMvPowerSeries.coeff_sub, ← TauCeti.NovikovSeries.coeff_sub]
      exact hs
    rw [HahnSeries.coeff_sub] at hs'
    exact sub_eq_zero.mp hs'
  have hmul : ∀ (X Y : Matrix J J R), (X * Y).map origin = X.map origin * Y.map origin := by
    intro X Y
    exact originMatrix_map_mul (D := D) (J := J) (K := K)
      (A := LaurentSeries (LaurentPolynomial ℂ)) p e origin hOr0 ho_add ho_mul X Y
  rw [hmul Θ (constA A + C'), hmul (constA A + C) Θ,
    hzero C' hC', hzero C hC] at h1
  exact h1.symm

/-- If a matrix over the completed signed bulk ring satisfies a descendant Euler equation with a
loop-constant correction determined by its residue, then the matrix multiplied on the left by the
inverse of its origin value satisfies the same equation with its own residue correction, provided
the origin value commutes with the constant cup matrix. -/
theorem normalized_euler_of_residue
    {D K J : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    [Fintype J] [DecidableEq J]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d : D, d ≠ 0 → 0 < e d) :
    let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id
        (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let euler (d : D) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    ∀ (M0 H : Matrix J J R),
      (∀ i j d m k z, z ≠ 0 → coef (H i j) d m k z = 0) →
      (∀ Q : Matrix J J R,
        (∀ i j d m k z, coef (Q i j) d m k z =
          if z = 0 then euler d m * coef (M0 i j) d m k (-1) else 0) →
        ∀ i j d m k z, euler d m * coef (M0 i j) d m k z =
          coef ((M0 * (H + Q) - H * M0) i j) d m k (z + 1)) →
      (∀ i j d m k z, 0 < z → coef (M0 i j) d m k z = 0) →
      (∀ i j k z, 0 < z → coef (Ring.inverse (M0.map origin) i j) 0 0 k z = 0) →
      (∀ i j k, coef (Ring.inverse (M0.map origin) i j) 0 0 k 0 =
        if i = j ∧ k = 0 then (1 : ℂ) else 0) →
      IsUnit (M0.map origin) →
      H * (M0.map origin) = (M0.map origin) * H →
      ∀ (Qs : Matrix J J R),
        (∀ i j d m k z, coef (Qs i j) d m k z =
          if z = 0 then euler d m *
            coef ((Ring.inverse (M0.map origin) * M0) i j) d m k (-1) else 0) →
        ∀ i j d m k z, euler d m *
          coef ((Ring.inverse (M0.map origin) * M0) i j) d m k z =
          coef (((Ring.inverse (M0.map origin) * M0) * (H + Qs) -
            H * (Ring.inverse (M0.map origin) * M0)) i j) d m k (z + 1) := by
  classical
  intro R origin coef euler M0 H hHloop hEulerAll hM0neg hInvPos hInvZero hUnit hHP
  obtain ⟨hOr0, ho_one, ho_add, ho_mul, ho_idem, hfo⟩ := origin_map_facts p e hp
  -- The weighted derivation and its loop projection.
  let iota : ℂ →+* LaurentSeries (LaurentPolynomial ℂ) :=
    (HahnSeries.C).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  let wgt : (D × (K →₀ ℕ)) →+ ℂ :=
    { toFun := fun t => ((e t.1 : ℝ) : ℂ) + ((Finsupp.degree t.2 : ℕ) : ℂ)
      map_zero' := by
        rw [Prod.fst_zero, Prod.snd_zero, map_zero e, map_zero Finsupp.degree,
          Complex.ofReal_zero, Nat.cast_zero, add_zero]
      map_add' := fun x y => by
        rw [Prod.fst_add, Prod.snd_add, map_add e, map_add Finsupp.degree,
          Complex.ofReal_add, Nat.cast_add]
        ring }
  let Eop : R →+ R := eulerWeightOp p e iota wgt
  let zInv : R :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ)))
        (HahnSeries.C (LaurentPolynomial.T (-1))))
  have hcoef_iota (c : ℂ) (a : LaurentSeries (LaurentPolynomial ℂ)) (k z : ℤ) :
      (((iota c * a).coeff k).coeff z) = c * ((a.coeff k).coeff z) := by
    dsimp only [iota]
    change (((HahnSeries.C (LaurentPolynomial.C c) * a).coeff k).coeff z) = _
    change ((((HahnSeries.single 0 (LaurentPolynomial.C c)) * a).coeff k).coeff z) = _
    rw [HahnSeries.coeff_single_zero_mul]
    change (((LaurentPolynomial.C c * a.coeff k).coeff z)) = _
    rw [← LaurentPolynomial.single_eq_C]
    rw [AddMonoidAlgebra.coeff_single_zero_mul]
  have hcoef_Eop (x : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (Eop x) d m k z = euler d m * coef x d m k z := by
    dsimp only [coef]
    rw [show ((Eop x).coeff d).coeff m =
        iota (wgt (d, m)) * ((x.coeff d).coeff m) from
      eulerWeightOp_coeff p e iota wgt x d m]
    rw [hcoef_iota]
    congr 1
  have hHC_mul (r : LaurentPolynomial ℂ)
      (a : LaurentSeries (LaurentPolynomial ℂ)) (k : ℤ) :
      (HahnSeries.C r * a).coeff k = r * a.coeff k := by
    change ((HahnSeries.single 0 r * a).coeff k) = r * a.coeff k
    rw [HahnSeries.coeff_single_zero_mul]
  have hcoef_zInv (x : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (zInv * x) d m k z = coef x d m k (z + 1) := by
    dsimp only [zInv, coef]
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul]
    rw [hHC_mul]
    rw [LaurentPolynomial.T_mul (-1), LaurentPolynomial.coeff_mul_T]
    congr 2
  let loopProjA (a : LaurentSeries (LaurentPolynomial ℂ)) :
      LaurentSeries (LaurentPolynomial ℂ) :=
    { coeff := fun k => LaurentPolynomial.C ((a.coeff k).coeff (-1))
      isPWO_support' := a.isPWO_support'.mono fun k hk h0 => hk (by simp [h0]) }
  have hloopProjA_coeff (a : LaurentSeries (LaurentPolynomial ℂ)) (k z : ℤ) :
      ((loopProjA a).coeff k).coeff z =
        if z = 0 then (a.coeff k).coeff (-1) else 0 := by
    dsimp only [loopProjA]
    change (LaurentPolynomial.C ((a.coeff k).coeff (-1))).coeff z = _
    rw [← LaurentPolynomial.single_eq_C ((a.coeff k).coeff (-1))]
    by_cases hz : z = 0
    · subst hz
      simp
    · simp [hz]
  have hloopZero : loopProjA 0 = 0 := by
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    rw [hloopProjA_coeff]
    simp
  let loopProj (x : R) : R :=
    { coeff := fun d =>
        { coeff := fun m => loopProjA ((x.coeff d).coeff m)
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            show loopProjA ((x.coeff d).coeff m) = 0
            rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, hloopZero] }
      finite_lt := fun C =>
        (x.finite_lt C).subset fun d hd => by
          refine ⟨fun hx0 => hd.1 ?_, hd.2⟩
          apply TauCeti.SuperMvPowerSeries.ext
          funext m
          show loopProjA ((x.coeff d).coeff m) =
            (0 : TauCeti.SuperMvPowerSeries p
              (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
                (LaurentSeries (LaurentPolynomial ℂ)))).coeff m
          rw [TauCeti.SuperMvPowerSeries.coeff_zero]
          have hxdm : (x.coeff d).coeff m =
              (0 : LaurentSeries (LaurentPolynomial ℂ)) := by
            rw [hx0]
            simp
          rw [hxdm, hloopZero] }
  have hloopProj_coeff (x : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (loopProj x) d m k z =
        if z = 0 then coef x d m k (-1) else 0 := by
    dsimp only [loopProj, coef]
    exact hloopProjA_coeff ((x.coeff d).coeff m) k z
  let Qof {J : Type} (A : Matrix J J R) : Matrix J J R :=
    Matrix.of fun i j => loopProj (Eop (A i j))
  have hQof_coeff {J : Type} (A : Matrix J J R) (i j : J) (d : D)
      (m : K →₀ ℕ) (k z : ℤ) :
      coef (Qof A i j) d m k z =
        if z = 0 then euler d m * coef (A i j) d m k (-1) else 0 := by
    dsimp only [Qof]
    rw [Matrix.of_apply, hloopProj_coeff]
    by_cases hz : z = 0
    · subst hz
      simp [hcoef_Eop]
    · simp [hz]
  have hEop_mul : ∀ x y : R, Eop (x * y) = Eop x * y + x * Eop y := fun x y =>
    eulerWeightOp_mul p e iota wgt x y
  have hEMat_mul : ∀ {J : Type} [Fintype J] (A B : Matrix J J R),
      (A * B).map Eop = A.map Eop * B + A * B.map Eop := by
    intro J _ A B
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [map_sum]
    simp only [Matrix.map_apply]
    simp_rw [hEop_mul]
    rw [Finset.sum_add_distrib]
  have hEop_origin_fixed (x : R) (hx : origin x = x) : Eop x = 0 := by
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    rw [eulerWeightOp_coeff]
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      have hw0 : wgt (0, 0) = 0 := by
        change ((e 0 : ℝ) : ℂ) + ((Finsupp.degree (0 : K →₀ ℕ) : ℕ) : ℂ) = 0
        rw [map_zero e, map_zero Finsupp.degree]
        simp
      rw [hw0, map_zero, zero_mul]
      rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]
    · have hxcoeff : ((x.coeff d).coeff m) = 0 := by
        rw [← hx]
        dsimp only [origin]
        by_cases hd : d = 0
        · subst hd
          have hm : m ≠ 0 := fun hm => hdm ⟨rfl, hm⟩
          rw [TauCeti.NovikovSeries.coeff_single_same,
            TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm]
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
            TauCeti.SuperMvPowerSeries.coeff_zero]
      rw [hxcoeff, mul_zero,
        TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]
  -- Coefficient arithmetic.
  have hcoef_add (a b : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (a + b) d m k z = coef a d m k z + coef b d m k z := by
    dsimp only [coef]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hcoef_sub (a b : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (a - b) d m k z = coef a d m k z - coef b d m k z := by
    dsimp only [coef]
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub_apply]
  have hcoef_one : ∀ {J : Type} [Fintype J] [DecidableEq J] (i j : J) (d : D)
      (m : K →₀ ℕ) (k z : ℤ),
      coef ((1 : Matrix J J R) i j) d m k z =
        if i = j ∧ d = 0 ∧ m = 0 ∧ k = 0 ∧ z = 0 then (1 : ℂ) else 0 := by
    intro J _ _ i j d m k z
    by_cases hij : i = j
    · subst hij
      have h1 : (1 : Matrix J J R) i i = (1 : R) := by
        rw [Matrix.one_apply, if_pos rfl]
      rw [h1]
      dsimp only [coef]
      by_cases hd : d = 0
      · subst hd
        rw [TauCeti.NovikovSeries.coeff_one, ite_eq_left rfl]
        by_cases hm : m = 0
        · subst hm
          rw [TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left rfl,
            HahnSeries.coeff_one]
          by_cases hk : k = 0
          · subst hk
            rw [ite_eq_left rfl, LaurentPolynomial.coeff_one]
            by_cases hz : z = 0 <;> simp [hz]
          · simp [hk]
        · rw [TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_right hm]
          simp [hm]
      · rw [TauCeti.NovikovSeries.coeff_one, ite_eq_right hd]
        simp [hd]
    · have h0 : (1 : Matrix J J R) i j = 0 := by
        rw [Matrix.one_apply, ite_eq_right hij]
      rw [h0]
      have hR0 : coef (0 : R) d m k z = 0 := by
        dsimp only [coef]
        simp
      rw [hR0]
      simp [hij]
  have hOriginMatMul : ∀ {J : Type} [Fintype J] [DecidableEq J]
      (A B : Matrix J J R), (A * B).map origin = A.map origin * B.map origin := by
    intro J _ _ A B
    exact originMatrix_map_mul (D := D) (J := J) (K := K)
      (A := LaurentSeries (LaurentPolynomial ℂ)) p e origin hOr0 ho_add ho_mul A B
  let P : Matrix J J R := M0.map origin
  let V : Matrix J J R := Ring.inverse P
  let M : Matrix J J R := V * M0
  let Q0 : Matrix J J R := Qof M0
  have hQ0 : ∀ i j d m k z, coef (Q0 i j) d m k z =
      if z = 0 then euler d m * coef (M0 i j) d m k (-1) else 0 := hQof_coeff M0
  have hEuler0 := hEulerAll Q0 hQ0
  have hPfixed : P.map origin = P := by
    refine Matrix.ext fun i j => ?_
    dsimp only [P]
    rw [Matrix.map_apply, Matrix.map_apply]
    exact ho_idem (M0 i j)
  have hVfixed : V.map origin = V := by
    have h := originMatrix_map_inverse (D := D) (J := J) (K := K)
      (A := LaurentSeries (LaurentPolynomial ℂ)) p e origin hOr0 ho_add ho_mul ho_one P hUnit
    rw [hPfixed] at h
    exact h
  have hVoff : ∀ i j d m k z, (d ≠ 0 ∨ m ≠ 0) → coef (V i j) d m k z = 0 := by
    intro i j d m k z hdm
    have he := congrArg (fun Z : Matrix J J R => Z i j) hVfixed
    rw [Matrix.map_apply] at he
    dsimp only [coef]
    rw [← he]
    exact hfo (V i j) d m k z hdm
  have hEopP : P.map Eop = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.zero_apply]
    apply hEop_origin_fixed
    dsimp only [P]
    rw [Matrix.map_apply]
    exact ho_idem (M0 i j)
  have hEop0 : Eop (0 : R) = 0 := map_zero Eop
  have hEopOne : Eop (1 : R) = 0 := by
    have h := hEop_mul (1 : R) 1
    simp only [mul_one, one_mul] at h
    have h2 : Eop 1 + 0 = Eop 1 + Eop 1 := by
      rw [add_zero]
      exact h
    have h3 : (0 : R) = Eop 1 := add_left_cancel h2
    exact h3.symm
  have hEopMatOne : (1 : Matrix J J R).map Eop = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.zero_apply]
    have hentry : (1 : Matrix J J R) i j = if i = j then (1 : R) else 0 :=
      Matrix.one_apply
    rw [hentry]
    by_cases hij : i = j
    · simp [hij, hEopOne]
    · simp [hij, hEop0]
  have hEopV : V.map Eop = 0 := by
    have hVP : (V * P).map Eop = 0 := by
      rw [Ring.inverse_mul_cancel P hUnit, hEopMatOne]
    have hprod := hEMat_mul (J := J) V P
    rw [hEopP, Matrix.mul_zero, add_zero] at hprod
    have hz : V.map Eop * P = 0 := by
      rw [← hprod]
      exact hVP
    have h4 : (V.map Eop * P) * V = 0 := by rw [hz, Matrix.zero_mul]
    rw [Matrix.mul_assoc, Ring.mul_inverse_cancel P hUnit, Matrix.mul_one] at h4
    exact h4
  have hM0z0 : ∀ i j d m k, (d ≠ 0 ∨ m ≠ 0) → coef (M0 i j) d m k 0 = 0 := by
    intro i j d m k hdm
    have heq := hEuler0 i j d m k 0
    have hHpos : ∀ i j d n a z, 0 < z → coef (H i j) d n a z = 0 :=
      fun i j d n a z hz => hHloop i j d n a z (ne_of_gt hz)
    have hQpos : ∀ i j d n a z, 0 < z → coef (Q0 i j) d n a z = 0 := by
      intro i j d n a z hz
      rw [hQ0 i j d n a z]
      simp [ne_of_gt hz]
    have hprodH : ∀ i j d n a z, 0 < z → coef ((M0 * H) i j) d n a z = 0 := by
      intro i j d n a z hz
      exact loopSupport_matrix_mul (V := J) (Γ := K) (M := D) p e
        (P := fun z => z ≤ 0) (Q := fun z => z ≤ 0) (R := fun z => z ≤ 0)
        (fun a b ha hb => add_nonpos ha hb) M0 H
        (fun i j d n a z hz' => hM0neg i j d n a z (lt_of_not_ge hz'))
        (fun i j d n a z hz' => hHpos i j d n a z (lt_of_not_ge hz'))
        i j d n a z (not_le.mpr hz)
    have hprodQ : ∀ i j d n a z, 0 < z → coef ((M0 * Q0) i j) d n a z = 0 := by
      intro i j d n a z hz
      exact loopSupport_matrix_mul (V := J) (Γ := K) (M := D) p e
        (P := fun z => z ≤ 0) (Q := fun z => z ≤ 0) (R := fun z => z ≤ 0)
        (fun a b ha hb => add_nonpos ha hb) M0 Q0
        (fun i j d n a z hz' => hM0neg i j d n a z (lt_of_not_ge hz'))
        (fun i j d n a z hz' => hQpos i j d n a z (lt_of_not_ge hz'))
        i j d n a z (not_le.mpr hz)
    have hprodHM : ∀ i j d n a z, 0 < z → coef ((H * M0) i j) d n a z = 0 := by
      intro i j d n a z hz
      exact loopSupport_matrix_mul (V := J) (Γ := K) (M := D) p e
        (P := fun z => z ≤ 0) (Q := fun z => z ≤ 0) (R := fun z => z ≤ 0)
        (fun a b ha hb => add_nonpos ha hb) H M0
        (fun i j d n a z hz' => hHpos i j d n a z (lt_of_not_ge hz'))
        (fun i j d n a z hz' => hM0neg i j d n a z (lt_of_not_ge hz'))
        i j d n a z (not_le.mpr hz)
    have hprod1 : coef ((M0 * (H + Q0)) i j) d m k 1 = 0 := by
      rw [Matrix.mul_add, Matrix.add_apply, hcoef_add,
        hprodH i j d m k 1 zero_lt_one, hprodQ i j d m k 1 zero_lt_one, add_zero]
    have hrhs : coef ((M0 * (H + Q0) - H * M0) i j) d m k 1 = 0 := by
      rw [Matrix.sub_apply, hcoef_sub, hprod1, hprodHM i j d m k 1 zero_lt_one, sub_zero]
    rw [show (0 : ℤ) + 1 = 1 by norm_num] at heq
    rw [hrhs] at heq
    have hw : euler d m ≠ 0 := by
      dsimp only [euler]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
      by_cases hd : d = 0
      · subst d
        rw [map_zero, zero_add]
        exact_mod_cast mt (Finsupp.degree_eq_zero_iff m).mp
          (hdm.resolve_left (not_not.mpr rfl))
      · exact (add_pos_of_pos_of_nonneg (hp d hd) (Nat.cast_nonneg _)).ne'
    exact (mul_eq_zero.mp heq).resolve_left hw
  have hE0nonpos : ∀ i j d n a z, 0 ≤ z → coef ((M0.map Eop) i j) d n a z = 0 := by
    intro i j d n a z hz
    rw [Matrix.map_apply, hcoef_Eop]
    by_cases hz0 : z = 0
    · subst hz0
      by_cases hdm : d = 0 ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := hdm
        have he0 : euler 0 0 = 0 := by simp [euler]
        rw [he0, zero_mul]
      · have hne : d ≠ 0 ∨ n ≠ 0 := by
          by_cases hd : d = 0
          · right
            intro hn
            exact hdm ⟨hd, hn⟩
          · left; exact hd
        rw [hM0z0 i j d n a hne, mul_zero]
    · have hzpos : 0 < z := by omega
      rw [hM0neg i j d n a z hzpos, mul_zero]
  have hVsub_one : ∀ i j d n a z, 0 ≤ z →
      coef ((V - (1 : Matrix J J R)) i j) d n a z = 0 := by
    intro i j d n a z hz
    rw [Matrix.sub_apply, hcoef_sub]
    by_cases hz0 : z = 0
    · subst hz0
      by_cases hdm : d = 0 ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := hdm
        by_cases hak : a = 0
        · subst hak
          rw [hInvZero i j 0, hcoef_one i j 0 0 0 0]
          by_cases hij : i = j <;> simp [hij]
        · rw [hInvZero i j a, hcoef_one i j 0 0 a 0]
          simp [hak]
      · have hne : d ≠ 0 ∨ n ≠ 0 := by
          by_cases hd : d = 0
          · right
            intro hn
            exact hdm ⟨hd, hn⟩
          · left; exact hd
        rw [hVoff i j d n a 0 hne, hcoef_one i j d n a 0]
        have hcond : ¬ (i = j ∧ d = 0 ∧ n = 0 ∧ a = 0 ∧ (0 : ℤ) = 0) := by
          rintro ⟨-, hd, hn, -, -⟩
          exact hdm ⟨hd, hn⟩
        rw [ite_eq_right hcond, sub_zero]
    · have hzpos : 0 < z := by omega
      by_cases hdm : d = 0 ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := hdm
        have hVp : coef (V i j) 0 0 a z = 0 := hInvPos i j a z hzpos
        rw [hVp, hcoef_one i j 0 0 a z]
        have hcond : ¬ (i = j ∧ (0 : D) = 0 ∧ (0 : K →₀ ℕ) = 0 ∧ a = 0 ∧ z = 0) := by
          rintro ⟨-, -, -, -, hzz⟩
          exact hz0 hzz
        rw [ite_eq_right hcond, sub_zero]
      · have hne : d ≠ 0 ∨ n ≠ 0 := by
          by_cases hd : d = 0
          · right
            intro hn
            exact hdm ⟨hd, hn⟩
          · left; exact hd
        rw [hVoff i j d n a z hne, hcoef_one i j d n a z]
        have hcond : ¬ (i = j ∧ d = 0 ∧ n = 0 ∧ a = 0 ∧ z = 0) := by
          rintro ⟨-, -, -, -, hzz⟩
          exact hz0 hzz
        rw [ite_eq_right hcond, sub_zero]
  have hproduct_support : ∀ i j d n a z, ¬ (z ≤ -2) →
      coef (((V - (1 : Matrix J J R)) * M0.map Eop) i j) d n a z = 0 := by
    intro i j d n a z hz
    exact loopSupport_matrix_mul (V := J) (Γ := K) (M := D) p e
      (P := fun z => z ≤ -1) (Q := fun z => z ≤ -1) (R := fun z => z ≤ -2)
      (fun a b ha hb => by omega) (V - (1 : Matrix J J R)) (M0.map Eop)
      (fun i j d n a z hz' => hVsub_one i j d n a z (by omega))
      (fun i j d n a z hz' => hE0nonpos i j d n a z (by omega))
      i j d n a z hz
  have hMEop : M.map Eop = V * M0.map Eop := by
    have h := hEMat_mul (J := J) V M0
    rw [hEopV, Matrix.zero_mul, zero_add] at h
    exact h
  have hsubprod : (V - (1 : Matrix J J R)) * M0.map Eop =
      M.map Eop - M0.map Eop := by
    rw [sub_mul, one_mul, ← hMEop]
  have hEop_eq : ∀ i j d n a,
      coef (Eop (M i j)) d n a (-1) = coef (Eop (M0 i j)) d n a (-1) := by
    intro i j d n a
    have h := hproduct_support i j d n a (-1) (by omega)
    rw [hsubprod, Matrix.sub_apply, hcoef_sub] at h
    have h' : coef ((M.map Eop) i j) d n a (-1) -
        coef ((M0.map Eop) i j) d n a (-1) = 0 := by
      simpa using h
    rw [Matrix.map_apply, Matrix.map_apply] at h'
    exact sub_eq_zero.mp h'
  have hEulerResidue : ∀ i j d m k,
      euler d m * coef (M i j) d m k (-1) =
        euler d m * coef (M0 i j) d m k (-1) := by
    intro i j d m k
    have h := hEop_eq i j d m k
    rw [hcoef_Eop, hcoef_Eop] at h
    exact h
  have hQofM_eq : Qof M = Qof M0 := by
    refine Matrix.ext fun i j => ?_
    have hfun : ∀ d n a z, coef (Qof M i j) d n a z = coef (Qof M0 i j) d n a z := by
      intro d n a z
      rw [hQof_coeff M i j d n a z, hQof_coeff M0 i j d n a z]
      by_cases hz : z = 0
      · subst hz
        simp [hEulerResidue i j d n a]
      · simp [hz]
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext n
    apply HahnSeries.ext
    funext a
    apply LaurentPolynomial.ext
    intro z
    exact hfun d n a z
  let ZinvMul (X : Matrix J J R) : Matrix J J R := Matrix.of fun i j => zInv * X i j
  have hM0Eop : M0.map Eop = ZinvMul (M0 * (H + Q0) - H * M0) := by
    refine Matrix.ext fun i j => ?_
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext n
    apply HahnSeries.ext
    funext a
    apply LaurentPolynomial.ext
    intro zz
    change coef ((M0.map Eop) i j) d n a zz =
      coef ((ZinvMul (M0 * (H + Q0) - H * M0)) i j) d n a zz
    rw [Matrix.map_apply, hcoef_Eop]
    dsimp only [ZinvMul]
    rw [Matrix.of_apply, hcoef_zInv]
    exact hEuler0 i j d n a zz
  have hzi_comm : ∀ a : R, zInv * a = a * zInv := by
    intro a
    apply TauCeti.NovikovSeries.ext
    intro d
    change TauCeti.NovikovSeries.coeff (zInv * a) d =
      TauCeti.NovikovSeries.coeff (a * zInv) d
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.NovikovSeries.coeff_mul_single_zero]
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    have hC_central : ∀ (c : LaurentSeries (LaurentPolynomial ℂ))
        (x : TauCeti.SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ)))),
        x * TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ))) c =
        TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ))) c * x := by
      intro c x
      apply TauCeti.SuperMvPowerSeries.ext
      funext m'
      rw [TauCeti.SuperMvPowerSeries.coeff_mul_C,
        TauCeti.SuperMvPowerSeries.coeff_C_mul]
      have hσ : (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))) ^ TauCeti.oddDegree p m' =
          AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ)) := one_pow _
      rw [hσ, AlgHom.id_apply, mul_comm]
    exact congrArg (fun x => x.coeff m)
      (hC_central (HahnSeries.C (LaurentPolynomial.T (-1))) (a.coeff d)).symm
  have hZinvMat : ∀ X : Matrix J J R, V * ZinvMul X = ZinvMul (V * X) := by
    intro X
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    dsimp only [ZinvMul]
    rw [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.of_apply]
    calc V i l * (zInv * X l j)
        = (V i l * zInv) * X l j := by rw [mul_assoc]
      _ = (zInv * V i l) * X l j := by rw [(hzi_comm (V i l)).symm]
      _ = zInv * (V i l * X l j) := by rw [mul_assoc]
  have hVH : V * H = H * V := by
    calc V * H = (V * H) * 1 := (Matrix.mul_one _).symm
      _ = (V * H) * (P * V) := by rw [Ring.mul_inverse_cancel P hUnit]
      _ = V * (H * P) * V := by simp only [Matrix.mul_assoc]
      _ = V * (P * H) * V := by rw [hHP]
      _ = (V * P) * H * V := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix J J R) * H * V := by rw [Ring.inverse_mul_cancel P hUnit]
      _ = H * V := by rw [Matrix.one_mul]
  have hVX : V * (M0 * (H + Q0) - H * M0) = M * (H + Q0) - H * M := by
    rw [Matrix.mul_sub]
    have h1 : V * (M0 * (H + Q0)) = M * (H + Q0) := by
      rw [Matrix.mul_assoc]
    have h2 : V * (H * M0) = H * M := by
      calc V * (H * M0) = (V * H) * M0 := (Matrix.mul_assoc V H M0).symm
        _ = (H * V) * M0 := by rw [hVH]
        _ = H * (V * M0) := Matrix.mul_assoc H V M0
        _ = H * M := rfl
    rw [h1, h2]
  have hMEop_eq : M.map Eop = ZinvMul (M * (H + Q0) - H * M) := by
    calc M.map Eop = (V * M0).map Eop := rfl
      _ = V * M0.map Eop := hMEop
      _ = V * ZinvMul (M0 * (H + Q0) - H * M0) := by rw [hM0Eop]
      _ = ZinvMul (V * (M0 * (H + Q0) - H * M0)) := hZinvMat _
      _ = ZinvMul (M * (H + Q0) - H * M) := by rw [hVX]
  have hEulerM_Q0 : ∀ i j d m k z, euler d m * coef (M i j) d m k z =
      coef ((M * (H + Q0) - H * M) i j) d m k (z + 1) := by
    intro i j d m k z
    have h := congrArg (fun A : Matrix J J R => coef (A i j) d m k z) hMEop_eq
    simp only [Matrix.map_apply, ZinvMul, Matrix.of_apply] at h
    rw [hcoef_Eop, hcoef_zInv] at h
    exact h
  intro Qs hQs
  have hQs_eq : Qs = Qof M := by
    refine Matrix.ext fun i j => ?_
    have hfun : ∀ d n a z, coef (Qs i j) d n a z = coef (Qof M i j) d n a z := by
      intro d n a z
      rw [hQs i j d n a z, hQof_coeff M i j d n a z]
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext n
    apply HahnSeries.ext
    funext a
    apply LaurentPolynomial.ext
    intro z
    exact hfun d n a z
  have hQs_Q0 : Qs = Q0 := hQs_eq.trans hQofM_eq
  intro i j d m k z
  rw [hQs_Q0]
  exact hEulerM_Q0 i j d m k z


/-- If a matrix over the completed signed bulk ring satisfies Euler's equation with a constant
matrix and a residue correction, then the constant matrix commutes with the origin value of the
matrix. -/
theorem origin_commute_of_euler
    {D K J : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    [Fintype J] [DecidableEq J]
    (p : K → ZMod 2) (e : D →+ ℝ) (hp : ∀ d : D, d ≠ 0 → 0 < e d) :
    let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id
        (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let euler (d : D) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    let constA (A : Matrix J J (LaurentSeries (LaurentPolynomial ℂ))) : Matrix J J R :=
      Matrix.of fun a b => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (A a b))
    ∀ (M0 : Matrix J J R) (A : Matrix J J (LaurentSeries (LaurentPolynomial ℂ))),
      (∀ Q : Matrix J J R,
        (∀ i j d m k z, coef (Q i j) d m k z =
          if z = 0 then euler d m * coef (M0 i j) d m k (-1) else 0) →
        ∀ i j d m k z, euler d m * coef (M0 i j) d m k z =
          coef ((M0 * (constA A + Q) - constA A * M0) i j) d m k (z + 1)) →
      constA A * M0.map origin = M0.map origin * constA A := by
  classical
  intro R origin coef euler constA M0 A hEulerAll
  -- The weighted derivation and its loop projection.
  let iota : ℂ →+* LaurentSeries (LaurentPolynomial ℂ) :=
    (HahnSeries.C).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  let wgt : (D × (K →₀ ℕ)) →+ ℂ :=
    { toFun := fun t => ((e t.1 : ℝ) : ℂ) + ((Finsupp.degree t.2 : ℕ) : ℂ)
      map_zero' := by
        rw [Prod.fst_zero, Prod.snd_zero, map_zero e, map_zero Finsupp.degree,
          Complex.ofReal_zero, Nat.cast_zero, add_zero]
      map_add' := fun x y => by
        rw [Prod.fst_add, Prod.snd_add, map_add e, map_add Finsupp.degree,
          Complex.ofReal_add, Nat.cast_add]
        ring }
  let Eop : R →+ R := eulerWeightOp p e iota wgt
  let zInv : R :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ)))
        (HahnSeries.C (LaurentPolynomial.T (-1))))
  have hcoef_iota (c : ℂ) (a : LaurentSeries (LaurentPolynomial ℂ)) (k z : ℤ) :
      (((iota c * a).coeff k).coeff z) = c * ((a.coeff k).coeff z) := by
    dsimp only [iota]
    change (((HahnSeries.C (LaurentPolynomial.C c) * a).coeff k).coeff z) = _
    change ((((HahnSeries.single 0 (LaurentPolynomial.C c)) * a).coeff k).coeff z) = _
    rw [HahnSeries.coeff_single_zero_mul]
    change (((LaurentPolynomial.C c * a.coeff k).coeff z)) = _
    rw [← LaurentPolynomial.single_eq_C]
    rw [AddMonoidAlgebra.coeff_single_zero_mul]
  have hcoef_Eop (x : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (Eop x) d m k z = euler d m * coef x d m k z := by
    dsimp only [coef]
    rw [show ((Eop x).coeff d).coeff m =
        iota (wgt (d, m)) * ((x.coeff d).coeff m) from
      eulerWeightOp_coeff p e iota wgt x d m]
    rw [hcoef_iota]
    congr 1
  have hHC_mul (r : LaurentPolynomial ℂ)
      (a : LaurentSeries (LaurentPolynomial ℂ)) (k : ℤ) :
      (HahnSeries.C r * a).coeff k = r * a.coeff k := by
    change ((HahnSeries.single 0 r * a).coeff k) = r * a.coeff k
    rw [HahnSeries.coeff_single_zero_mul]
  have hcoef_zInv (x : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (zInv * x) d m k z = coef x d m k (z + 1) := by
    dsimp only [zInv, coef]
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul]
    rw [hHC_mul]
    rw [LaurentPolynomial.T_mul (-1), LaurentPolynomial.coeff_mul_T]
    congr 2
  let loopProjA (a : LaurentSeries (LaurentPolynomial ℂ)) :
      LaurentSeries (LaurentPolynomial ℂ) :=
    { coeff := fun k => LaurentPolynomial.C ((a.coeff k).coeff (-1))
      isPWO_support' := a.isPWO_support'.mono fun k hk h0 => hk (by simp [h0]) }
  have hloopProjA_coeff (a : LaurentSeries (LaurentPolynomial ℂ)) (k z : ℤ) :
      ((loopProjA a).coeff k).coeff z =
        if z = 0 then (a.coeff k).coeff (-1) else 0 := by
    dsimp only [loopProjA]
    change (LaurentPolynomial.C ((a.coeff k).coeff (-1))).coeff z = _
    rw [← LaurentPolynomial.single_eq_C ((a.coeff k).coeff (-1))]
    by_cases hz : z = 0
    · subst hz
      simp
    · simp [hz]
  have hloopZero : loopProjA 0 = 0 := by
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    rw [hloopProjA_coeff]
    simp
  let loopProj (x : R) : R :=
    { coeff := fun d =>
        { coeff := fun m => loopProjA ((x.coeff d).coeff m)
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            show loopProjA ((x.coeff d).coeff m) = 0
            rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, hloopZero] }
      finite_lt := fun C =>
        (x.finite_lt C).subset fun d hd => by
          refine ⟨fun hx0 => hd.1 ?_, hd.2⟩
          apply TauCeti.SuperMvPowerSeries.ext
          funext m
          show loopProjA ((x.coeff d).coeff m) =
            (0 : TauCeti.SuperMvPowerSeries p
              (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
                (LaurentSeries (LaurentPolynomial ℂ)))).coeff m
          rw [TauCeti.SuperMvPowerSeries.coeff_zero]
          have hxdm : (x.coeff d).coeff m =
              (0 : LaurentSeries (LaurentPolynomial ℂ)) := by
            rw [hx0]
            simp
          rw [hxdm, hloopZero] }
  have hloopProj_coeff (x : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef (loopProj x) d m k z =
        if z = 0 then coef x d m k (-1) else 0 := by
    dsimp only [loopProj, coef]
    exact hloopProjA_coeff ((x.coeff d).coeff m) k z
  let Qof {J : Type} (A : Matrix J J R) : Matrix J J R :=
    Matrix.of fun i j => loopProj (Eop (A i j))
  have hQof_coeff {J : Type} (A : Matrix J J R) (i j : J) (d : D)
      (m : K →₀ ℕ) (k z : ℤ) :
      coef (Qof A i j) d m k z =
        if z = 0 then euler d m * coef (A i j) d m k (-1) else 0 := by
    dsimp only [Qof]
    rw [Matrix.of_apply, hloopProj_coeff]
    by_cases hz : z = 0
    · subst hz
      simp [hcoef_Eop]
    · simp [hz]
  have hEop_mul : ∀ x y : R, Eop (x * y) = Eop x * y + x * Eop y := fun x y =>
    eulerWeightOp_mul p e iota wgt x y
  have hEMat_mul : ∀ {J : Type} [Fintype J] (A B : Matrix J J R),
      (A * B).map Eop = A.map Eop * B + A * B.map Eop := by
    intro J _ A B
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [map_sum]
    simp only [Matrix.map_apply]
    simp_rw [hEop_mul]
    rw [Finset.sum_add_distrib]
  have hEop_origin_fixed (x : R) (hx : origin x = x) : Eop x = 0 := by
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    rw [eulerWeightOp_coeff]
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      have hw0 : wgt (0, 0) = 0 := by
        change ((e 0 : ℝ) : ℂ) + ((Finsupp.degree (0 : K →₀ ℕ) : ℕ) : ℂ) = 0
        rw [map_zero e, map_zero Finsupp.degree]
        simp
      rw [hw0, map_zero, zero_mul]
      rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]
    · have hxcoeff : ((x.coeff d).coeff m) = 0 := by
        rw [← hx]
        dsimp only [origin]
        by_cases hd : d = 0
        · subst hd
          have hm : m ≠ 0 := fun hm => hdm ⟨rfl, hm⟩
          rw [TauCeti.NovikovSeries.coeff_single_same,
            TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm]
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
            TauCeti.SuperMvPowerSeries.coeff_zero]
      rw [hxcoeff, mul_zero,
        TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]

  let Q0 : Matrix J J R := Qof M0
  have hQ0 : ∀ i j d m k z, coef (Q0 i j) d m k z =
      if z = 0 then euler d m * coef (M0 i j) d m k (-1) else 0 := hQof_coeff M0
  have hEuler0 := hEulerAll Q0 hQ0
  have hQzero : ∀ i j, ((Q0 i j).coeff 0).coeff 0 = 0 := by
    intro i j
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    change coef (Q0 i j) 0 0 k z = 0
    rw [hQ0 i j 0 0 k z]
    by_cases hz : z = 0
    · subst hz
      have he0 : euler 0 0 = 0 := by simp [euler]
      simp [he0]
    · simp [hz]
  have hzero : ∀ i j k z, coef ((M0 * (constA A + Q0) - constA A * M0) i j) 0 0 k z = 0 := by
    intro i j k z
    have h := hEuler0 i j 0 (0 : K →₀ ℕ) k (z - 1)
    have hz : z - 1 + 1 = z := by ring
    rw [hz] at h
    have he0 : euler 0 0 = 0 := by simp [euler]
    rw [he0, zero_mul] at h
    exact h.symm
  have hC0 : ∀ i j, (((0 : Matrix J J R) i j).coeff 0).coeff 0 = 0 := by
    intro i j
    simp
  refine origin_commute_constant p e hp A M0 0 Q0 hC0 hQzero ?_
  simpa only [add_zero] using hzero

end HodgeAtoms
