module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Extract the coefficient of the loop parameter at integer exponent `z` from a loop-valued
Novikov super series, yielding an additive map to scalar-valued Novikov super series. -/
def loopCoeffHom {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ) :
    𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) →+ 𝒮(p,e,LaurentSeries ℂ) where
  toFun a :=
    { coeff := fun d =>
        { coeff := fun m =>
            { coeff := fun k => (((a.coeff d).coeff m).coeff k).coeff z
              isPWO_support' := ((a.coeff d).coeff m).isPWO_support.mono fun k hk => by
                change ((a.coeff d).coeff m).coeff k ≠ 0
                intro h0
                apply hk
                change (((a.coeff d).coeff m).coeff k).coeff z = 0
                rw [h0]
                simp }
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            apply HahnSeries.ext
            funext k
            show (((a.coeff d).coeff m).coeff k).coeff z = 0
            rw [(a.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, HahnSeries.coeff_zero]
            simp }
      finite_lt := fun C => (a.finite_lt C).subset fun d hd => by
        refine ⟨fun ha => hd.1 ?_, hd.2⟩
        apply TauCeti.SuperMvPowerSeries.ext
        funext m
        apply HahnSeries.ext
        funext k
        show (((a.coeff d).coeff m).coeff k).coeff z = 0
        rw [ha, TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
        simp }
  map_zero' := by
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    change ((((0 : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))).coeff d).coeff m).coeff k).coeff z = 0
    rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
    simp
  map_add' a b := by
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    change ((((a + b).coeff d).coeff m).coeff k).coeff z =
      (((a.coeff d).coeff m).coeff k).coeff z + (((b.coeff d).coeff m).coeff k).coeff z
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- The `(d, m, k)` coefficient of `loopCoeffHom p e z a` is the `z`-th loop coefficient of the
`(d, m, k)` coefficient of `a`. -/
theorem loopCoeffHom_coeff {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ)
    (a : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) (d : D) (m : K →₀ ℕ) (k : ℤ) :
    (((loopCoeffHom p e z a).coeff d).coeff m).coeff k =
      (((a.coeff d).coeff m).coeff k).coeff z :=
  by rfl

/-- Constant complex scalars embedded into the loop-valued Novikov super series ring. -/
def loopConstR {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    ℂ →+* 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) where
  toFun x := TauCeti.NovikovSeries.single (0 : D)
    (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C x)))
  map_one' := by
    rw [map_one, map_one, map_one]
    exact TauCeti.NovikovSeries.single_zero_one
  map_mul' x y := by
    rw [map_mul, map_mul, map_mul, TauCeti.NovikovSeries.single_mul_single, zero_add]
  map_zero' := by
    rw [map_zero, map_zero, map_zero, TauCeti.NovikovSeries.single_zero]
  map_add' x y := by
    rw [map_add, map_add, map_add, TauCeti.NovikovSeries.single_add]

/-- Unfolding formula for `loopConstR`. -/
theorem loopConstR_apply {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (x : ℂ) :
    loopConstR p e x = TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C x))) :=
  by rfl

/-- Constant complex scalars embedded into the scalar-valued Novikov super series ring. -/
def loopConstS {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    ℂ →+* 𝒮(p,e,LaurentSeries ℂ) where
  toFun x := TauCeti.NovikovSeries.single (0 : D)
    (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C x))
  map_one' := by
    rw [map_one, map_one]
    exact TauCeti.NovikovSeries.single_zero_one
  map_mul' x y := by
    rw [map_mul, map_mul, TauCeti.NovikovSeries.single_mul_single, zero_add]
  map_zero' := by
    rw [map_zero, map_zero, TauCeti.NovikovSeries.single_zero]
  map_add' x y := by
    rw [map_add, map_add, TauCeti.NovikovSeries.single_add]

/-- Unfolding formula for `loopConstS`. -/
theorem loopConstS_apply {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (x : ℂ) :
    loopConstS p e x = TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C x)) :=
  by rfl

/-- Entrywise in a matrix: a loop-valued matrix becomes the matrix of formal power
series whose `n`-th coefficient is the `n`-th loop coefficient of each entry. -/
def loopToPS {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (M : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    Matrix K K (PowerSeries 𝒮(p,e,LaurentSeries ℂ)) :=
  M.map fun a => PowerSeries.mk fun n : ℕ => loopCoeffHom p e (n : ℤ) a

/-- When `σ` computes Novikov super substitution along `V`, loop bulk substitution along `V`
is equivalent to commuting with `loopCoeffHom` at every loop exponent `z`. -/
theorem isLoopBulkSubstitution_iff_loopCoeffHom
    {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (V : K → 𝒮(p,e,LaurentSeries ℂ))
    (σ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ))
    (hσ : ∀ a, NovikovSuperSubstitution p e V a (σ a))
    (a b : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    IsLoopBulkSubstitution p e V a b ↔
      ∀ z : ℤ, σ (loopCoeffHom p e z a) = loopCoeffHom p e z b := by
  rw [isLoopBulkSubstitution_iff]
  constructor
  · intro h z
    obtain ⟨az, bz, hcoeff, hsub⟩ := h z
    have haz : az = loopCoeffHom p e z a := by
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      rw [loopCoeffHom_coeff]
      exact (hcoeff d m k).1
    have hbz : bz = loopCoeffHom p e z b := by
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      rw [loopCoeffHom_coeff]
      exact (hcoeff d m k).2
    rw [haz, hbz] at hsub
    exact NovikovSuperSubstitution_unique_output p e V _ _ _ (hσ _) hsub
  · intro h z
    refine ⟨loopCoeffHom p e z a, loopCoeffHom p e z b, ?_, ?_⟩
    · intro d m k
      exact ⟨loopCoeffHom_coeff p e z a d m k, loopCoeffHom_coeff p e z b d m k⟩
    · rw [← h z]
      exact hσ (loopCoeffHom p e z a)

/-- Left multiplication by a constant complex scalar commutes with `loopCoeffHom`. -/
theorem loopCoeffHom_const_mul {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ) (x : ℂ)
    (a : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    loopCoeffHom p e z (loopConstR p e x * a) =
      loopConstS p e x * loopCoeffHom p e z a := by
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  rw [loopCoeffHom_coeff]
  have hL := (novikovSuper_smul_eq_mul (par := p) (energy := e)
    (HahnSeries.C (LaurentPolynomial.C x)) a).1
  have hR := (novikovSuper_smul_eq_mul (par := p) (energy := e)
    (HahnSeries.C x) (loopCoeffHom p e z a)).1
  rw [loopConstR_apply, ← hL, loopConstS_apply, ← hR]
  rw [TauCeti.NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul,
    TauCeti.NovikovSeries.coeff_smul, TauCeti.SuperMvPowerSeries.coeff_smul]
  simp only [smul_eq_mul, HahnSeries.C_apply]
  rw [HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single_zero_mul,
    LaurentPolynomial.coeff_C_mul, loopCoeffHom_coeff]

/-- Right multiplication by a constant complex scalar commutes with `loopCoeffHom`. -/
theorem loopCoeffHom_mul_const {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ) (x : ℂ)
    (a : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    loopCoeffHom p e z (a * loopConstR p e x) =
      loopCoeffHom p e z a * loopConstS p e x := by
  have hL1 := (novikovSuper_smul_eq_mul (par := p) (energy := e)
    (HahnSeries.C (LaurentPolynomial.C x)) a).1
  have hL2 := (novikovSuper_smul_eq_mul (par := p) (energy := e)
    (HahnSeries.C (LaurentPolynomial.C x)) a).2
  have hR1 := (novikovSuper_smul_eq_mul (par := p) (energy := e)
    (HahnSeries.C x) (loopCoeffHom p e z a)).1
  have hR2 := (novikovSuper_smul_eq_mul (par := p) (energy := e)
    (HahnSeries.C x) (loopCoeffHom p e z a)).2
  rw [loopConstR_apply, ← hL2, hL1, ← loopConstR_apply, loopCoeffHom_const_mul,
    loopConstS_apply, ← hR1, hR2, ← loopConstS_apply]

/-- The `z`-th loop coefficient of a constant complex scalar is the scalar at `z = 0` and `0`
otherwise. -/
theorem loopCoeffHom_const {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ) (x : ℂ) :
    loopCoeffHom p e z (loopConstR p e x) = if z = 0 then loopConstS p e x else 0 := by
  classical
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  rw [loopCoeffHom_coeff, loopConstR_apply]
  by_cases hd : d = 0
  · subst hd
    rw [TauCeti.NovikovSeries.coeff_single_same]
    by_cases hm : m = 0
    · subst hm
      rw [TauCeti.SuperMvPowerSeries.coeff_C, if_pos rfl, HahnSeries.C_apply,
        HahnSeries.coeff_single]
      by_cases hk : k = 0
      · subst hk
        rw [if_pos rfl]
        have hC : (LaurentPolynomial.C x).coeff z = if 0 = z then x else 0 := by
          have h := LaurentPolynomial.coeff_C_mul_T x 0 z
          rw [LaurentPolynomial.T_zero, mul_one] at h
          exact h
        rw [hC]
        by_cases hz : z = 0
        · subst hz
          rw [if_pos rfl, if_pos rfl, loopConstS_apply, TauCeti.NovikovSeries.coeff_single_same,
            TauCeti.SuperMvPowerSeries.coeff_C, if_pos rfl, HahnSeries.C_apply,
            HahnSeries.coeff_single, if_pos rfl]
        · rw [if_neg (Ne.symm hz), if_neg hz, TauCeti.NovikovSeries.coeff_zero,
            TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
      · rw [if_neg hk]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hz : z = 0
        · rw [if_pos hz, loopConstS_apply, TauCeti.NovikovSeries.coeff_single_same,
            TauCeti.SuperMvPowerSeries.coeff_C, if_pos rfl, HahnSeries.C_apply,
            HahnSeries.coeff_single, if_neg hk]
        · rw [if_neg hz, TauCeti.NovikovSeries.coeff_zero,
            TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
    · rw [TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm, HahnSeries.coeff_zero]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hz : z = 0
      · rw [if_pos hz, loopConstS_apply, TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm, HahnSeries.coeff_zero]
      · rw [if_neg hz, TauCeti.NovikovSeries.coeff_zero,
          TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
  · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd, TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hz : z = 0
    · rw [if_pos hz, loopConstS_apply, TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
    · rw [if_neg hz, TauCeti.NovikovSeries.coeff_zero,
        TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]

/-- Extracting the `z`-th loop coefficient entrywise commutes with two-sided multiplication by
constant complex matrices. -/
theorem loopCoeffHom_map_conj {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ)
    (U V : Matrix K K ℂ) (A : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    (U.map (loopConstR p e) * A * V.map (loopConstR p e)).map (loopCoeffHom p e z) =
      U.map (loopConstS p e) * A.map (loopCoeffHom p e z) * V.map (loopConstS p e) := by
  apply Matrix.ext
  intro i j
  show loopCoeffHom p e z ((U.map (loopConstR p e) * A * V.map (loopConstR p e)) i j) =
    (U.map (loopConstS p e) * A.map (loopCoeffHom p e z) * V.map (loopConstS p e)) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, loopCoeffHom_mul_const, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, loopCoeffHom_const_mul]
  rfl

/-- Extracting the `z`-th loop coefficient commutes with applying a loop-valued matrix to a
constant complex vector. -/
theorem loopCoeffHom_mulVec {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (z : ℤ)
    (A : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) (u : K → ℂ) :
    (fun i => loopCoeffHom p e z (A.mulVec (fun j => loopConstR p e (u j)) i)) =
      (A.map (loopCoeffHom p e z)).mulVec (fun j => loopConstS p e (u j)) := by
  funext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [loopCoeffHom_mul_const]
  rfl

/-- For loop-valued Novikov super series whose negative loop coefficients vanish, the `n`-th
nonnegative loop coefficient of a product is the Cauchy convolution of the nonnegative loop
coefficients of the factors. -/
theorem loopCoeffHom_mul_nonneg {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (a b : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (ha : ∀ z : ℤ, z < 0 → loopCoeffHom p e z a = 0)
    (hb : ∀ z : ℤ, z < 0 → loopCoeffHom p e z b = 0) (n : ℕ) :
    loopCoeffHom p e (n : ℤ) (a * b) =
      ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
        loopCoeffHom p e (t.1 : ℤ) a * loopCoeffHom p e (t.2 : ℤ) b := by
  classical
  have ha_coeff : ∀ d m k (z : ℤ), z < 0 → (((a.coeff d).coeff m).coeff k).coeff z = 0 := by
    intro d m k z hz
    have h0 := congrArg (fun s : 𝒮(p,e,LaurentSeries ℂ) => ((s.coeff d).coeff m).coeff k) (ha z hz)
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero] at h0
    exact h0
  have hb_coeff : ∀ d m k (z : ℤ), z < 0 → (((b.coeff d).coeff m).coeff k).coeff z = 0 := by
    intro d m k z hz
    have h0 := congrArg (fun s : 𝒮(p,e,LaurentSeries ℂ) => ((s.coeff d).coeff m).coeff k) (hb z hz)
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero] at h0
    exact h0
  have hlaurent_mul : ∀ (x y : LaurentPolynomial ℂ),
      (∀ z : ℤ, z < 0 → x.coeff z = 0) → (∀ z : ℤ, z < 0 → y.coeff z = 0) →
      (x * y).coeff (n : ℤ) =
        ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, x.coeff (t.1 : ℤ) * y.coeff (t.2 : ℤ) := by
    intro x y hx hy
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    let img : Finset ℤ := (Finset.HasAntidiagonal.antidiagonal n).image (fun t : ℕ × ℕ => (t.1 : ℤ))
    let S : Finset ℤ := x.coeff.support ∪ img
    have h1 : ∑ h ∈ x.coeff.support, x.coeff h * y.coeff (-h + (n : ℤ)) =
        ∑ h ∈ S, x.coeff h * y.coeff (-h + (n : ℤ)) := by
      refine Finset.sum_subset Finset.subset_union_left fun h _ hnot => ?_
      have hx0 : x.coeff h = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [hx0, zero_mul]
    have h2 : ∑ h ∈ img, x.coeff h * y.coeff (-h + (n : ℤ)) =
        ∑ h ∈ S, x.coeff h * y.coeff (-h + (n : ℤ)) := by
      refine Finset.sum_subset Finset.subset_union_right fun h _ hnot => ?_
      by_cases hneg : h < 0
      · rw [hx h hneg, zero_mul]
      · by_cases hgt : (n : ℤ) < h
        · rw [hy (-h + (n : ℤ)) (by omega), mul_zero]
        · exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(h.toNat, n - h.toNat), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]
            omega
          · omega
    have h3 : ∑ h ∈ img, x.coeff h * y.coeff (-h + (n : ℤ)) =
        ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, x.coeff (t.1 : ℤ) * y.coeff (t.2 : ℤ) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hsum : t.1 + t.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
        have heq : -(t.1 : ℤ) + (n : ℤ) = (t.2 : ℤ) := by omega
        rw [heq]
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h1 : t₁.1 = t₂.1 := Int.ofNat.inj hEq
        have hs1 : t₁.1 + t₁.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht₁
        have hs2 : t₂.1 + t₂.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht₂
        exact Prod.ext h1 (by omega)
    rw [h1, ← h2, h3]
  let lpCoeffHom (z : ℤ) : LaurentPolynomial ℂ →+ ℂ :=
    { toFun := fun f => f.coeff z
      map_zero' := by simp
      map_add' := fun f g => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  let hahnCoeffHom (k : ℤ) : LaurentSeries ℂ →+ ℂ :=
    { toFun := fun f => f.coeff k
      map_zero' := HahnSeries.coeff_zero
      map_add' := fun f g => HahnSeries.coeff_add }
  let hahnLoopHom (k : ℤ) (z : ℤ) : LaurentSeries (LaurentPolynomial ℂ) →+ ℂ :=
    (lpCoeffHom z).comp
      { toFun := fun f => f.coeff k
        map_zero' := HahnSeries.coeff_zero
        map_add' := fun f g => HahnSeries.coeff_add }
  have hhahn_mul : ∀ (x y : LaurentSeries (LaurentPolynomial ℂ))
      (xz yz : ℕ → LaurentSeries ℂ),
      (∀ t k, (xz t).coeff k = (x.coeff k).coeff (t : ℤ)) →
      (∀ t k, (yz t).coeff k = (y.coeff k).coeff (t : ℤ)) →
      (∀ k (z : ℤ), z < 0 → (x.coeff k).coeff z = 0) →
      (∀ k (z : ℤ), z < 0 → (y.coeff k).coeff z = 0) →
      ∀ k : ℤ, ((x * y).coeff k).coeff (n : ℤ) =
        ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, (xz t.1 * yz t.2).coeff k := by
    intro x y xz yz hxz hyz hx hy k
    rw [HahnSeries.coeff_mul]
    change lpCoeffHom (n : ℤ) (∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support k,
      x.coeff ij.1 * y.coeff ij.2) = _
    rw [map_sum]
    have hstep : ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support k,
        lpCoeffHom (n : ℤ) (x.coeff ij.1 * y.coeff ij.2) =
        ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support k,
          ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
            (x.coeff ij.1).coeff (t.1 : ℤ) * (y.coeff ij.2).coeff (t.2 : ℤ) := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      exact hlaurent_mul (x.coeff ij.1) (y.coeff ij.2) (hx ij.1) (hy ij.2)
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [HahnSeries.coeff_mul]
    have step : ∑ ij ∈ Finset.antidiagonal (xz t.1).isPWO_support (yz t.2).isPWO_support k,
        (xz t.1).coeff ij.1 * (yz t.2).coeff ij.2 =
        ∑ ij ∈ Finset.antidiagonal (xz t.1).isPWO_support (yz t.2).isPWO_support k,
          (x.coeff ij.1).coeff (↑t.1) * (y.coeff ij.2).coeff (↑t.2) :=
      Finset.sum_congr rfl fun ij _ => by rw [hxz t.1 ij.1, hyz t.2 ij.2]
    rw [step]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      refine ⟨?_, ?_, hij.2.2⟩
      · intro h0
        apply hij.1
        rw [hxz t.1 ij.1, h0]
        simp
      · intro h0
        apply hij.2.1
        rw [hyz t.2 ij.2, h0]
        simp
    · intro ij hij hnot
      rw [Finset.mem_antidiagonal] at hij hnot
      have h0 : (xz t.1).coeff ij.1 = 0 ∨ (yz t.2).coeff ij.2 = 0 := by
        by_contra hboth
        push_neg at hboth
        exact hnot ⟨hboth.1, hboth.2, hij.2.2⟩
      rw [← hxz t.1 ij.1, ← hyz t.2 ij.2]
      rcases h0 with h | h
      · rw [h, zero_mul]
      · rw [h, mul_zero]
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  by_cases hm : TauCeti.OddSquarefree p m
  · apply HahnSeries.ext
    funext k
    rw [loopCoeffHom_coeff]
    let s := (finite_add_eq_of_energy hp he d).toFinset
    have hs : ∀ q, q ∈ s ↔ q.1 + q.2 = d := fun q => Set.Finite.mem_toFinset _
    rw [novikovSuper_coeff_mul a b d s hs hm]
    change hahnLoopHom k (n : ℤ) (∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) • ((a.coeff q.1).coeff r.1 * (b.coeff q.2).coeff r.2)) = _
    rw [map_sum]
    have hL : ∑ q ∈ s, hahnLoopHom k (n : ℤ) (∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
          ((a.coeff q.1).coeff r.1 * (b.coeff q.2).coeff r.2)) =
        ∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
            ((((loopCoeffHom p e (t.1 : ℤ) a).coeff q.1).coeff r.1 *
              ((loopCoeffHom p e (t.2 : ℤ) b).coeff q.2).coeff r.2).coeff k) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_zsmul_unit]
      have hhm := hhahn_mul ((a.coeff q.1).coeff r.1) ((b.coeff q.2).coeff r.2)
        (fun t => ((loopCoeffHom p e (t : ℤ) a).coeff q.1).coeff r.1)
        (fun t => ((loopCoeffHom p e (t : ℤ) b).coeff q.2).coeff r.2)
        (fun t k' => loopCoeffHom_coeff p e (t : ℤ) a q.1 r.1 k')
        (fun t k' => loopCoeffHom_coeff p e (t : ℤ) b q.2 r.2 k')
        (ha_coeff q.1 r.1) (hb_coeff q.2 r.2) k
      change ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
        ((((a.coeff q.1).coeff r.1 * (b.coeff q.2).coeff r.2).coeff k).coeff (n : ℤ)) = _
      rw [hhm, Finset.smul_sum]
    rw [hL]
    rw [TauCeti.NovikovSeries.coeff_sum, superCoeff_sum]
    change _ = hahnCoeffHom k (∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (((loopCoeffHom p e (t.1 : ℤ) a * loopCoeffHom p e (t.2 : ℤ) b).coeff d).coeff m))
    rw [map_sum]
    have hR : ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
        hahnCoeffHom k (((loopCoeffHom p e (t.1 : ℤ) a *
          loopCoeffHom p e (t.2 : ℤ) b).coeff d).coeff m) =
        ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
            ((((loopCoeffHom p e (t.1 : ℤ) a).coeff q.1).coeff r.1 *
              ((loopCoeffHom p e (t.2 : ℤ) b).coeff q.2).coeff r.2).coeff k) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [novikovSuper_coeff_mul _ _ d s hs hm, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact map_zsmul_unit (hahnCoeffHom k) _ _
    rw [hR]
    trans (∑ q ∈ s, ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
        ((((loopCoeffHom p e (t.1 : ℤ) a).coeff q.1).coeff r.1 *
          ((loopCoeffHom p e (t.2 : ℤ) b).coeff q.2).coeff r.2).coeff k))
    · refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
    · exact Finset.sum_comm
  · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
      TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]

/-- If `A` is an invertible matrix of loop-valued Novikov super series such that both `A` and
`Ring.inverse A` have no negative loop coefficients, then loop bulk substitution covariance of
`Ring.inverse A` implies the same covariance for `A`. -/
theorem loopCoeff_subst_inv_of_pos
    {K D : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (U : Matrix K K ℂ) (hU : IsUnit U)
    (A : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) (hA : IsUnit A)
    (hposA : ∀ i j d m k (z : ℤ), z < 0 → ((((A i j).coeff d).coeff m).coeff k).coeff z = 0)
    (hposB : ∀ i j d m k (z : ℤ), z < 0 →
      ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z = 0)
    (V : K → 𝒮(p,e,LaurentSeries ℂ))
    (σ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ))
    (hσ : ∀ a, NovikovSuperSubstitution p e V a (σ a))
    (hBsub : ∀ i j, IsLoopBulkSubstitution p e V ((Ring.inverse A) i j)
      ((U.map (loopConstR p e) * Ring.inverse A * (Ring.inverse U).map (loopConstR p e)) i j)) :
    ∀ i j, IsLoopBulkSubstitution p e V (A i j)
      ((U.map (loopConstR p e) * A * (Ring.inverse U).map (loopConstR p e)) i j) := by
  classical
  let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
  let S₀ := 𝒮(p,e,LaurentSeries ℂ)
  have hpos_iff : ∀ (M : Matrix K K R),
      (∀ i j d m k (z : ℤ), z < 0 → ((((M i j).coeff d).coeff m).coeff k).coeff z = 0) →
      ∀ i j (z : ℤ), z < 0 → loopCoeffHom p e z (M i j) = 0 := by
    intro M hM i j z hz
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_zero,
      TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
    exact hM i j d m k z hz
  have hAneg : ∀ i j (z : ℤ), z < 0 → loopCoeffHom p e z (A i j) = 0 := hpos_iff A hposA
  have hBneg : ∀ i j (z : ℤ), z < 0 → loopCoeffHom p e z ((Ring.inverse A) i j) = 0 := hpos_iff (Ring.inverse A) hposB
  have htoPS_mul : ∀ (M N : Matrix K K R),
      (∀ i j (z : ℤ), z < 0 → loopCoeffHom p e z (M i j) = 0) →
      (∀ i j (z : ℤ), z < 0 → loopCoeffHom p e z (N i j) = 0) →
      loopToPS p e (M * N) = loopToPS p e M * loopToPS p e N := by
    intro M N hM hN
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    simp only [loopToPS, Matrix.map_apply]
    rw [PowerSeries.coeff_mk, Matrix.mul_apply, map_sum, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [loopCoeffHom_mul_nonneg p e hp he _ _ (hM i k) (hN k j) n, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [loopToPS, Matrix.map_apply, PowerSeries.coeff_mk]
  have htoPS_one : loopToPS p e (1 : Matrix K K R) = 1 := by
    have hconst : ∀ n : ℕ, loopCoeffHom p e (n : ℤ) (1 : R) = if n = 0 then (1 : S₀) else 0 := by
      intro n
      rw [show (1 : R) = loopConstR p e 1 from (map_one (loopConstR p e)).symm,
        loopCoeffHom_const]
      by_cases hn : n = 0
      · subst hn
        rw [if_pos (by decide : ((0 : ℕ) : ℤ) = 0), if_pos rfl, map_one]
      · rw [if_neg (by omega : (n : ℤ) ≠ 0), if_neg hn]
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    by_cases hij : i = j
    · subst hij
      show PowerSeries.coeff n (PowerSeries.mk fun m : ℕ =>
          loopCoeffHom p e (m : ℤ) ((1 : Matrix K K R) i i)) =
        PowerSeries.coeff n ((1 : Matrix K K (PowerSeries S₀)) i i)
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        hconst]
    · simp only [loopToPS, Matrix.map_apply, Matrix.one_apply_ne hij, PowerSeries.coeff_mk,
        map_zero]
  have hAB : loopToPS p e A * loopToPS p e (Ring.inverse A) = 1 := by
    rw [← htoPS_mul A (Ring.inverse A) hAneg hBneg, Ring.mul_inverse_cancel A hA, htoPS_one]
  have hBA : loopToPS p e (Ring.inverse A) * loopToPS p e A = 1 := by
    rw [← htoPS_mul (Ring.inverse A) A hBneg hAneg, Ring.inverse_mul_cancel A hA, htoPS_one]
  let φ : Matrix K K (PowerSeries S₀) →+* Matrix K K (PowerSeries S₀) :=
    (PowerSeries.map σ).mapMatrix
  have hφeq : φ = (PowerSeries.map σ).mapMatrix := rfl
  have hφAB : φ (loopToPS p e A) * φ (loopToPS p e (Ring.inverse A)) = 1 := by
    rw [← map_mul, hAB, map_one]
  have hφBA : φ (loopToPS p e (Ring.inverse A)) * φ (loopToPS p e A) = 1 := by
    rw [← map_mul, hBA, map_one]
  let cPS : ℂ →+* PowerSeries S₀ := PowerSeries.C.comp (loopConstS p e)
  let CU : Matrix K K (PowerSeries S₀) := cPS.mapMatrix U
  let CUi : Matrix K K (PowerSeries S₀) := cPS.mapMatrix (Ring.inverse U)
  have hcPS : cPS = PowerSeries.C.comp (loopConstS p e) := rfl
  have hCU : CU = cPS.mapMatrix U := rfl
  have hCUi : CUi = cPS.mapMatrix (Ring.inverse U) := rfl
  have hCU_CUi : CU * CUi = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel U hU, map_one]
  have hCUi_CU : CUi * CU = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel U hU, map_one]
  have htoPS_conj : ∀ (M : Matrix K K R),
      loopToPS p e (U.map (loopConstR p e) * M * (Ring.inverse U).map (loopConstR p e)) =
        CU * loopToPS p e M * CUi := by
    intro M
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    show PowerSeries.coeff n (PowerSeries.mk fun m : ℕ =>
      loopCoeffHom p e (m : ℤ)
        ((U.map (loopConstR p e) * M * (Ring.inverse U).map (loopConstR p e)) i j)) =
      PowerSeries.coeff n ((CU * loopToPS p e M * CUi) i j)
    rw [PowerSeries.coeff_mk]
    have hconj : loopCoeffHom p e (n : ℤ)
        ((U.map (loopConstR p e) * M * (Ring.inverse U).map (loopConstR p e)) i j) =
        (U.map (loopConstS p e) * M.map (loopCoeffHom p e (n : ℤ)) *
          (Ring.inverse U).map (loopConstS p e)) i j := by
      have h := loopCoeffHom_map_conj p e (n : ℤ) U (Ring.inverse U) M
      have h' := congrArg (fun X : Matrix K K S₀ => X i j) h
      rw [Matrix.map_apply] at h'
      exact h'
    rw [hconj,
      show (U.map (loopConstS p e) * M.map (loopCoeffHom p e (n : ℤ)) *
            (Ring.inverse U).map (loopConstS p e)) i j =
          ∑ l, ∑ k, U.map (loopConstS p e) i k * M.map (loopCoeffHom p e (n : ℤ)) k l *
            (Ring.inverse U).map (loopConstS p e) l j from by
        simp only [Matrix.mul_apply, Finset.sum_mul]]
    have hR : (CU * loopToPS p e M * CUi) i j =
        ∑ l, ∑ k, CU i k * (loopToPS p e M) k l * CUi l j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hR]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [loopToPS, Matrix.map_apply, hCU, hCUi, hcPS, RingHom.mapMatrix_apply,
      RingHom.comp_apply, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
  have hφB : φ (loopToPS p e (Ring.inverse A)) = CU * loopToPS p e (Ring.inverse A) * CUi := by
    rw [← htoPS_conj (Ring.inverse A)]
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    rw [hφeq, RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [loopToPS, Matrix.map_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact ((isLoopBulkSubstitution_iff_loopCoeffHom p e V σ hσ _ _).mp (hBsub i j)) (n : ℤ)
  have hφA : φ (loopToPS p e A) = CU * loopToPS p e A * CUi := by
    calc φ (loopToPS p e A)
        = φ (loopToPS p e A) * 1 := (mul_one _).symm
      _ = φ (loopToPS p e A) * ((CU * loopToPS p e (Ring.inverse A) * CUi) * (CU * loopToPS p e A * CUi)) := by
            have hconj_BA : (CU * loopToPS p e (Ring.inverse A) * CUi) * (CU * loopToPS p e A * CUi) = 1 := by
              calc (CU * loopToPS p e (Ring.inverse A) * CUi) * (CU * loopToPS p e A * CUi)
                  = CU * loopToPS p e (Ring.inverse A) * (CUi * CU) * loopToPS p e A * CUi := by simp only [mul_assoc]
                _ = CU * (loopToPS p e (Ring.inverse A) * loopToPS p e A) * CUi := by rw [hCUi_CU, mul_one]; simp only [mul_assoc]
                _ = CU * CUi := by rw [hBA, mul_one]
                _ = 1 := hCU_CUi
            rw [hconj_BA]
      _ = (φ (loopToPS p e A) * φ (loopToPS p e (Ring.inverse A))) * (CU * loopToPS p e A * CUi) := by
            rw [← hφB]
            exact (mul_assoc _ _ _).symm
      _ = CU * loopToPS p e A * CUi := by rw [hφAB, one_mul]
  intro i j
  rw [isLoopBulkSubstitution_iff_loopCoeffHom p e V σ hσ]
  intro z
  by_cases hz : 0 ≤ z
  · have hEq := congrArg (fun M : Matrix K K (PowerSeries S₀) =>
      PowerSeries.coeff z.toNat (M i j)) (hφA.trans (htoPS_conj A).symm)
    rw [hφeq, RingHom.mapMatrix_apply, Matrix.map_apply, PowerSeries.coeff_map] at hEq
    simp only [loopToPS, Matrix.map_apply, PowerSeries.coeff_mk] at hEq
    rw [Int.toNat_of_nonneg hz] at hEq
    exact hEq
  · have hzneg : z < 0 := lt_of_not_ge hz
    rw [hAneg i j z hzneg, map_zero]
    have hconj : loopCoeffHom p e z
        ((U.map (loopConstR p e) * A * (Ring.inverse U).map (loopConstR p e)) i j) =
        (U.map (loopConstS p e) * A.map (loopCoeffHom p e z) *
          (Ring.inverse U).map (loopConstS p e)) i j := by
      have h := loopCoeffHom_map_conj p e z U (Ring.inverse U) A
      have h' := congrArg (fun X : Matrix K K S₀ => X i j) h
      rw [Matrix.map_apply] at h'
      exact h'
    have hzero : A.map (loopCoeffHom p e z) = 0 := by
      apply Matrix.ext
      intro i' j'
      exact hAneg i' j' z hzneg
    rw [hconj, hzero, Matrix.mul_zero, Matrix.zero_mul]
    rfl

end HodgeAtoms
