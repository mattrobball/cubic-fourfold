module

public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import TauCeti.RingTheory.LaurentSeries.Multiplication
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public section



open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical

namespace HodgeAtoms

/-- The scalar tower from `ℂ` acting coefficientwise on Laurent series, via the algebra.
The library does not provide this instance; it holds since the coefficientwise scalar
action commutes with the ring action on Laurent series. -/
local instance ComplexLaurentSeriesTower :
    IsScalarTower ℂ (LaurentSeries ℂ) (LaurentSeries ℂ) where
  smul_assoc a b x := by
    rw [smul_eq_mul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, smul_eq_mul,
      mul_assoc]


/-- The composition-factorial coefficient of the exponential series of `t`:
`descS t 0 0 = 1`, `descS t 0 (n+1) = 0`, and
`descS t (a+1) n = ∑_{j ≤ n} descS t a j * t (n - j)`. -/
private def descS {H : Type*} [Ring H] (t : ℕ → H) : ℕ → ℕ → H
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, n => ∑ j ∈ Finset.range (n + 1), descS t a j * t (n - j)

private theorem descS_zero_zero {H : Type*} [Ring H] (t : ℕ → H) : descS t 0 0 = 1 := rfl

private theorem descS_zero_succ {H : Type*} [Ring H] (t : ℕ → H) (n : ℕ) :
    descS t 0 (n + 1) = 0 := rfl

private theorem descS_succ {H : Type*} [Ring H] (t : ℕ → H) (a n : ℕ) :
    descS t (a + 1) n = ∑ j ∈ Finset.range (n + 1), descS t a j * t (n - j) := rfl

/-- A product of two monomial Laurent polynomials with cohomology-valued coefficients. -/
private theorem monomial_mul {H : Type*} [Ring H] (X Y : H) (i j : ℤ) :
    (LaurentPolynomial.C X * LaurentPolynomial.T i) * (LaurentPolynomial.C Y * LaurentPolynomial.T j) =
      LaurentPolynomial.C (X * Y) * LaurentPolynomial.T (i + j) := by
  have hTi := (LaurentPolynomial.commute_T i (LaurentPolynomial.C Y)).eq
  calc (LaurentPolynomial.C X * LaurentPolynomial.T i) *
        (LaurentPolynomial.C Y * LaurentPolynomial.T j)
      = LaurentPolynomial.C X * (LaurentPolynomial.T i *
          (LaurentPolynomial.C Y * LaurentPolynomial.T j)) := mul_assoc _ _ _
    _ = LaurentPolynomial.C X * ((LaurentPolynomial.T i * LaurentPolynomial.C Y) *
          LaurentPolynomial.T j) := by
      rw [← mul_assoc (LaurentPolynomial.T i) (LaurentPolynomial.C Y) (LaurentPolynomial.T j)]
    _ = LaurentPolynomial.C X * ((LaurentPolynomial.C Y * LaurentPolynomial.T i) *
          LaurentPolynomial.T j) := by rw [hTi]
    _ = LaurentPolynomial.C X * (LaurentPolynomial.C Y *
          (LaurentPolynomial.T i * LaurentPolynomial.T j)) := by
      rw [mul_assoc (LaurentPolynomial.C Y) (LaurentPolynomial.T i) (LaurentPolynomial.T j)]
    _ = (LaurentPolynomial.C X * LaurentPolynomial.C Y) *
          (LaurentPolynomial.T i * LaurentPolynomial.T j) := by rw [← mul_assoc]
    _ = LaurentPolynomial.C (X * Y) * LaurentPolynomial.T (i + j) := by
      rw [← map_mul, ← LaurentPolynomial.T_add]

/-- Coefficients of `Tmk t ^ a` where `Tmk t` is the power series built from `t` and the
monomial `T (-1)` in a Laurent-polynomial extension. -/
private theorem coeff_pow_Tmk {H : Type*} [Ring H] (t : ℕ → H) (a n : ℕ) :
    let Tmk : PowerSeries (LaurentPolynomial H) :=
      PowerSeries.mk fun k => LaurentPolynomial.C (t k) * LaurentPolynomial.T (-1)
    PowerSeries.coeff n (Tmk ^ a) =
      LaurentPolynomial.C (descS t a n) * LaurentPolynomial.T (-(a : ℤ)) := by
  dsimp only
  induction a generalizing n with
  | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn
        simp [descS_zero_zero]
      · rw [ite_eq_right hn]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [descS_zero_succ]
  | succ a ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      have hant := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a' b => PowerSeries.coeff a' ((PowerSeries.mk fun k =>
          LaurentPolynomial.C (t k) * LaurentPolynomial.T (-1)) ^ a) *
          PowerSeries.coeff b (PowerSeries.mk fun k =>
          LaurentPolynomial.C (t k) * LaurentPolynomial.T (-1))) n
      rw [hant]
      simp only [PowerSeries.coeff_mk]
      rw [Finset.sum_congr rfl (g := fun s =>
          LaurentPolynomial.C (descS t a s * t (n - s)) * LaurentPolynomial.T (-(a : ℤ) - 1)) ?_]
      · rw [← Finset.sum_mul, ← map_sum, descS_succ]
        have hcast : ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 := by push_cast; ring
        rw [hcast]
        have hze : -((a : ℤ) + 1) = -(a : ℤ) - 1 := by ring
        rw [hze]
      · intro s hs
        rw [ih s, monomial_mul]
        have hcast : (-(a : ℤ)) + (-1 : ℤ) = -(a : ℤ) - 1 := by ring
        rw [hcast]

/-- Representation of a Laurent-series product as a finite sum over an interval of exponents. -/
private theorem laurent_coeff_mul_eq_sum {R : Type*} [NonUnitalNonAssocSemiring R]
    (f g : LaurentSeries R) {a b : ℤ}
    (hf : ∀ j : ℤ, j < a → f.coeff j = 0) (hg : ∀ j : ℤ, j < b → g.coeff j = 0) (n : ℤ) :
    (f * g).coeff n = ∑ i ∈ Finset.Icc a (n - b), f.coeff i * g.coeff (n - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij _
    obtain ⟨hi, hj, hij⟩ := Finset.mem_antidiagonal.mp hij
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra h
      push Not at h
      exact (HahnSeries.mem_support f i).mp hi (hf i (by omega))
    · have hj0 : b ≤ j := by
        by_contra h
        push Not at h
        exact (HahnSeries.mem_support g j).mp hj (hg j (by omega))
      omega
  · rintro ⟨i, j⟩ hij _ ⟨i', j'⟩ hij' _ h
    subst h
    obtain ⟨_, _, hsum⟩ := Finset.mem_antidiagonal.mp hij
    obtain ⟨_, _, hsum'⟩ := Finset.mem_antidiagonal.mp hij'
    have h2 : j = j' := by omega
    subst h2
    rfl
  · intro i _hiN hi0
    have hfc : f.coeff i ≠ 0 := by
      intro h0
      exact hi0 (by rw [h0, zero_mul])
    have hgc : g.coeff (n - i) ≠ 0 := by
      intro h0
      exact hi0 (by rw [h0, mul_zero])
    refine ⟨(i, n - i), Finset.mem_antidiagonal.mpr ⟨?_, ?_, by omega⟩, hi0, rfl⟩
    · exact (HahnSeries.mem_support f i).mpr hfc
    · exact (HahnSeries.mem_support g (n - i)).mpr hgc
  · rintro ⟨i, j⟩ hij _
    obtain ⟨_, _, hij⟩ := Finset.mem_antidiagonal.mp hij
    have hj : n - i = j := by omega
    simp [hj]

/-- Reindexing a sum over `Icc a (a + t)` as a sum over `range (t + 1)`. -/
private theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (a : ℤ) {t : ℕ} :
    ∑ i ∈ Finset.Icc a (a + (t : ℤ)), F i = ∑ s ∈ Finset.range (t + 1), F (a + (s : ℤ)) := by
  refine Finset.sum_bij (fun i _ => (i - a).toNat) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ i - a by omega)
    omega
  · intro i₁ h₁ i₂ h₂ h
    rw [Finset.mem_Icc] at h₁ h₂
    have e1 : ((i₁ - a).toNat : ℤ) = i₁ - a := Int.toNat_of_nonneg (by omega)
    have e2 : ((i₂ - a).toNat : ℤ) = i₂ - a := Int.toNat_of_nonneg (by omega)
    omega
  · intro s hs
    rw [Finset.mem_range] at hs
    refine ⟨a + (s : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hsub : a + (s : ℤ) - a = (s : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
    have e : i = a + ((i - a).toNat : ℤ) := by omega
    conv_lhs => rw [e]

private theorem laurent_coeff_mul_eq_range {R : Type*} [NonUnitalNonAssocSemiring R]
    (f g : LaurentSeries R)
    (hf : ∀ j : ℤ, j < 0 → f.coeff j = 0) (hg : ∀ j : ℤ, j < 0 → g.coeff j = 0) (n : ℕ) :
    (f * g).coeff ((n : ℕ) : ℤ) =
      ∑ s ∈ Finset.range (n + 1), f.coeff (s : ℤ) * g.coeff ((n - s : ℕ) : ℤ) := by
  rw [laurent_coeff_mul_eq_sum f g hf hg ((n : ℕ) : ℤ), show ((n : ℕ) : ℤ) - 0 = 0 + ((n : ℕ) : ℤ) by omega,
    sum_Icc_eq_sum_range (fun i : ℤ => f.coeff i * g.coeff (((n : ℕ) : ℤ) - i)) 0]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  rw [zero_add, show ((n : ℕ) : ℤ) - (s : ℤ) = ((n - s : ℕ) : ℤ) by omega]

/-- Product with support in `{j ≥ a + b}` vanishes below `a + b`, when the factors have support
in `{j ≥ a}` and `{j ≥ b}`. -/
private theorem laurent_coeff_mul_of_neg {R : Type*} [NonUnitalNonAssocSemiring R]
    (f g : LaurentSeries R) {a b : ℤ}
    (hf : ∀ j : ℤ, j < a → f.coeff j = 0) (hg : ∀ j : ℤ, j < b → g.coeff j = 0)
    {n : ℤ} (hn : n < a + b) :
    (f * g).coeff n = 0 := by
  rw [laurent_coeff_mul_eq_sum f g hf hg n]
  have h37 : n - b < a := by omega
  rw [Finset.Icc_eq_empty_of_lt h37]
  simp

/-- Convolution reindexed over `range`, keeping the shift on the second index. -/
private theorem laurent_coeff_mul_reindex {R : Type*} [NonUnitalNonAssocSemiring R]
    (f g : LaurentSeries R) {a b : ℤ} {t : ℕ}
    (hf : ∀ j : ℤ, j < a → f.coeff j = 0) (hg : ∀ j : ℤ, j < b → g.coeff j = 0) :
    (f * g).coeff (a + ((b + (t : ℤ)))) =
      ∑ s ∈ Finset.range (t + 1), f.coeff (a + (s : ℤ)) * g.coeff (b + ((t - s : ℕ) : ℤ)) := by
  rw [laurent_coeff_mul_eq_sum f g hf hg (a + (b + (t : ℤ))),
    show a + (b + (t : ℤ)) - b = a + (t : ℤ) by omega,
    sum_Icc_eq_sum_range (fun i : ℤ => f.coeff i * g.coeff (a + (b + (t:ℤ)) - i)) a]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  rw [show a + (b + (t : ℤ)) - (a + (s : ℤ)) = b + ((t - s : ℕ) : ℤ) by omega]

/-- Multiplication by a basis vector pairing back: expanding `y * b j` in the basis `b`
absorbs the two basis coordinates. -/
private theorem repr_pairing {J : Type*} [Fintype J] {H : Type*} [Ring H]
    [Algebra ℂ H]
    (b : Module.Basis J ℂ H) (x y : H) (i j : J) :
    ∑ l, b.repr (x * b l) i * b.repr (y * b j) l = b.repr (x * y * b j) i := by
  have h1 : ∀ l, x * (b.repr (y * b j) l • b l) = b.repr (y * b j) l • (x * b l) :=
    fun l => Algebra.mul_smul_comm (b.repr (y * b j) l) x (b l)
  -- Algebra.mul_smul_comm : s • y commutes with left multiplication: x * s • y = s • (x * y)
  have h2 : ∑ l, b.repr (y * b j) l • (x * b l) = x * (∑ l, b.repr (y * b j) l • b l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (h1 l).symm
  calc ∑ l, b.repr (x * b l) i * b.repr (y * b j) l
      = ∑ l, b.repr (y * b j) l * b.repr (x * b l) i :=
        Finset.sum_congr rfl fun l _ => mul_comm _ _
    _ = ∑ l, (b.repr (y * b j) l • b.repr (x * b l)) i := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
    _ = (∑ l, b.repr (y * b j) l • b.repr (x * b l)) i := (Finset.sum_apply' i).symm
    _ = (∑ l, b.repr (b.repr (y * b j) l • (x * b l))) i := by
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul]
    _ = b.repr (∑ l, b.repr (y * b j) l • (x * b l)) i := by
        rw [map_sum (b.repr)]
    _ = (b.repr (x * (∑ l, b.repr (y * b j) l • b l))) i := by rw [h2]
    _ = (b.repr (x * (y * b j))) i := by rw [b.sum_repr (y * b j)]
    _ = (b.repr (x * y * b j)) i := by rw [mul_assoc]

/-- A negative matrix power as a power of the negation. -/
private theorem neg_matrix_pow {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J (LaurentSeries ℂ)) (n : ℕ) :
    (-M) ^ n = (-1 : ℂ) ^ n • M ^ n := by
  induction n with
  | zero => simp only [pow_zero, one_smul]
  | succ m ih =>
      refine Matrix.ext fun i j => ?_
      rw [pow_succ (-M) m, Matrix.mul_apply, pow_succ M m, Matrix.smul_apply,
        Matrix.mul_apply, pow_succ (-1 : ℂ) m]
      simp only [Matrix.neg_apply, ih, Matrix.smul_apply]
      calc ∑ j_1, (-1 : ℂ) ^ m • (M ^ m) i j_1 * -(M j_1 j)
          = ∑ j_1, (-1 : ℂ) ^ m • ((M ^ m) i j_1 * -(M j_1 j)) :=
            Finset.sum_congr rfl fun l _ =>
              smul_mul_assoc ((-1 : ℂ) ^ m) ((M ^ m) i l) (-(M l j))
        _ = ∑ j_1, (-1 : ℂ) ^ m • -((M ^ m) i j_1 * M j_1 j) :=
            Finset.sum_congr rfl fun l _ =>
              congrArg ((-1 : ℂ) ^ m • ·) (mul_neg ((M ^ m) i l) (M l j))
        _ = ∑ j_1, -((-1 : ℂ) ^ m • ((M ^ m) i j_1 * M j_1 j)) :=
            Finset.sum_congr rfl fun l _ => smul_neg ((-1 : ℂ) ^ m) ((M ^ m) i l * M l j)
        _ = -(∑ j_1, (-1 : ℂ) ^ m • ((M ^ m) i j_1 * M j_1 j)) :=
            Finset.sum_neg_distrib (fun j_1 => (-1 : ℂ) ^ m • ((M ^ m) i j_1 * M j_1 j))
        _ = -((-1 : ℂ) ^ m • ∑ j_1, (M ^ m) i j_1 * M j_1 j) := by
            rw [← Finset.smul_sum]
        _ = ((-1 : ℂ) ^ m * -1) • ∑ j_1, (M ^ m) i j_1 * M j_1 j := by
            rw [mul_smul, neg_one_smul, smul_neg]

/-- The coefficients of the exponential series of `t` vanish below the power. -/
private theorem descS_eq_zero_of_lt {H : Type*} [Ring H] {t : ℕ → H} (ht : t 0 = 0) :
    ∀ {a n : ℕ}, n < a → descS t a n = 0 := by
  intro a
  induction a with
  | zero => intro n h; omega
  | succ a ih =>
      intro n hn
      rw [descS_succ]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases hla : j < a
      · rw [ih hla, zero_mul]
      · have hja : j = a := by omega
        subst hja
        have hn0 : n - j = 0 := by omega
        rw [hn0, ht, mul_zero]

/-- The binomial collapse of the truncated exponential product. -/
private theorem antidiagonal_inv_factorial_neg_one {m : ℕ} :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (-1 : ℂ) ^ p.2 * ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) =
        if m = 0 then 1 else 0 := by
  have hbin : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((1 : ℂ) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
          ((-1 : ℂ) ^ ab.2 * (ab.2.factorial : ℂ)⁻¹)) =
        ((1 : ℂ) + (-1 : ℂ)) ^ m * (m.factorial : ℂ)⁻¹ := by
    rw [(Commute.all (1 : ℂ) (-1 : ℂ)).add_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab' : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    subst hab'
    have h1 : ((ab.1 + ab.2).choose ab.1 : ℂ) * (ab.1.factorial : ℂ) *
        (ab.2.factorial : ℂ) = ((ab.1 + ab.2).factorial : ℂ) := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial ab.1 ab.2
    have h2 : (ab.1.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.1.factorial_ne_zero
    have h3 : (ab.2.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.2.factorial_ne_zero
    have h4 : ((ab.1 + ab.2).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (ab.1 + ab.2).factorial_ne_zero
    have hchoose : ((ab.1 + ab.2).choose ab.1 : ℂ) =
        ((ab.1 + ab.2).factorial : ℂ) / ((ab.1.factorial : ℂ) * (ab.2.factorial : ℂ)) := by
      rw [eq_div_iff (mul_ne_zero h2 h3), ← mul_assoc]
      exact h1
    rw [nsmul_eq_mul, hchoose, one_pow]
    field_simp
  calc
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (-1 : ℂ) ^ p.2 * ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹)
      = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((1 : ℂ) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
            ((-1 : ℂ) ^ ab.2 * (ab.2.factorial : ℂ)⁻¹) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [one_pow]
          ring
    _ = ((1 : ℂ) + (-1 : ℂ)) ^ m * (m.factorial : ℂ)⁻¹ := hbin
    _ = if m = 0 then 1 else 0 := by
          by_cases hm : m = 0
          · subst hm; norm_num
          · rw [show (1 : ℂ) + (-1 : ℂ) = 0 by ring, zero_pow hm, zero_mul,
              ite_eq_right hm]

/-- The entries of the cup-product matrix vanish at nonpositive coefficients. -/
private theorem cup_entry_coeff_eq_zero {J K Λ : Type} [Fintype J] [LinearOrder K]
    [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (p : K → ZMod 2)
    (u : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (i l : J) (r : ℤ) (hr : r ≤ 0) :
    (∑ a : J, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b l) i)).coeff r = 0 := by
  classical
  have hcoeff : (∑ a : J, ((u a).coeff 0).coeff 0 *
        HahnSeries.C (b.repr (b a * b l) i)).coeff r =
      ∑ a : J, (((u a).coeff 0).coeff 0 *
        HahnSeries.C (b.repr (b a * b l) i)).coeff r :=
    map_sum (HahnSeries.coeff.addMonoidHom r) _ _
  rw [hcoeff]
  refine Finset.sum_eq_zero fun a _ => ?_
  exact HahnSeries.coeff_mul_single_zero.trans
    (by rw [hu a r hr, zero_mul])

/-- The entries of `cup ^ m` vanish below degree `m`. -/
private theorem cup_pow_coeff_eq_zero_of_lt {J K Λ : Type} [Fintype J] [LinearOrder K]
    [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (p : K → ZMod 2)
    (u : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (i j : J) (m : ℕ) (r : ℤ) (hr : r < (m : ℤ)) :
    (((Matrix.of fun i l =>
      ∑ a : J, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b l) i)) ^ m) i j).coeff r = 0 := by
  classical
  induction m generalizing i j r with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [ite_eq_left rfl, HahnSeries.coeff_one]
        have hr' : r ≠ (0 : ℤ) := by omega
        rw [ite_eq_right hr']
      · rw [ite_eq_right hij, HahnSeries.coeff_zero]
  | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hcoeff : (∑ l : J, ((Matrix.of fun i l =>
          ∑ a : J, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b l) i)) ^ m) i l *
          (Matrix.of fun i l =>
          ∑ a : J, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b l) i)) l j).coeff r =
          ∑ l : J, (((Matrix.of fun i l =>
          ∑ a : J, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b l) i)) ^ m) i l *
          (Matrix.of fun i l =>
          ∑ a : J, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b l) i)) l j).coeff r :=
        map_sum (HahnSeries.coeff.addMonoidHom r) _ _
      rw [hcoeff]
      refine Finset.sum_eq_zero fun l _ => ?_
      refine laurent_coeff_mul_of_neg (a := (m : ℤ)) (b := 1) _ _ ?_ ?_ (by omega)
      · intro s hs
        exact ih i l s hs
      · intro s hs
        exact cup_entry_coeff_eq_zero Y b D energy p u hu l j s (by omega)

/-- Expansion of `b.repr (t m * b j) l` through the basis, for `m ≥ 1`: it is the
`m`-th coefficient of the `u`-series times the structure constants of the basis. -/
private theorem repr_tm_mul_basis
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (p : K → ZMod 2)
    (u : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (t : ℕ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (ht : ∀ m : ℕ, 1 ≤ m → ∀ l : J,
      b.repr (t m) l = (((u l).coeff 0).coeff 0).coeff (m : ℤ))
    (m : ℕ) (hm : 1 ≤ m) (l j : J) :
    b.repr (t m * b j) l =
      ∑ a₀ : J, (((u a₀).coeff 0).coeff 0).coeff (m : ℤ) *
        b.repr (b a₀ * b j) l := by
  classical
  conv_lhs => rw [← b.sum_repr (t m), Finset.sum_mul]
  rw [show (∑ a₀, (b.repr (t m) a₀) • b a₀ * b j) =
      ∑ a₀, (b.repr (t m) a₀) • (b a₀ * b j) from
    Finset.sum_congr rfl fun a₀ _ => Algebra.smul_mul_assoc _ _ _]
  have h1 : b.repr (∑ a₀, (b.repr (t m) a₀) • (b a₀ * b j)) =
      ∑ a₀, (b.repr (t m) a₀) • b.repr (b a₀ * b j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a₀ _ => map_smul _ _ _
  rw [h1, Finset.sum_apply' l]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ht m hm a₀]

/-- Coefficients of the matrix power of the cup matrix in terms of the composition series
`descS t`: for `t k = τ (0, k)` with `t 0 = 0` and
`b.repr (t k) l = ((u l).coeff 0 .coeff 0).coeff k` (`k ≥ 1`), the `n`-th coefficient of the
`i j`-entry of `cup ^ a` is `b.repr (descS t a n * b j) i`. -/
private theorem cup_pow_coeff_eq_repr_descS
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (p : K → ZMod 2)
    (u : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (t : ℕ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (ht0 : t 0 = 0)
    (ht : ∀ m : ℕ, 1 ≤ m → ∀ l : J,
      b.repr (t m) l = (((u l).coeff 0).coeff 0).coeff (m : ℤ))
    (i j : J) (a n : ℕ) :
    b.repr (descS t a n * b j) i =
      (((Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
        HahnSeries.C (b.repr (b a₀ * b j') i')) ^ a) i j).coeff (n : ℤ) := by
  classical
  induction a generalizing j n with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      by_cases hn : n = 0
      · subst hn
        rw [descS_zero_zero, one_mul, Module.Basis.repr_self_apply]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ite_eq_left rfl, HahnSeries.coeff_one,
            ite_eq_left (Nat.cast_zero : ((0 : ℕ) : ℤ) = 0)]
        · have hji : ¬ j = i := fun h => hij h.symm
          rw [ite_eq_right hji, ite_eq_right hij, HahnSeries.coeff_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [descS_zero_succ, zero_mul, map_zero, Finsupp.zero_apply]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, HahnSeries.coeff_one,
            ite_eq_right (by exact_mod_cast Nat.succ_ne_zero m : ¬ (((m + 1 : ℕ)) : ℤ) = 0)]
        · rw [ite_eq_right hij, HahnSeries.coeff_zero]
  | succ a ih =>
      have hms : ∀ s ∈ Finset.range n, 1 ≤ n - s := by
        intro s hs
        have h := Finset.mem_range.mp hs
        omega
      have hsum2' : ∀ s ∈ Finset.range n, b.repr (descS t a s * t (n - s) * b j) i =
          ∑ l, b.repr (descS t a s * b l) i *
            ∑ a₀, (((u a₀).coeff 0).coeff 0).coeff ((n - s : ℕ) : ℤ) *
              b.repr (b a₀ * b j) l := by
        intro s hs
        rw [← repr_pairing b (descS t a s) (t (n - s)) i j]
        have key : ∀ l, b.repr (t (n - s) * b j) l =
            ∑ a₀, (((u a₀).coeff 0).coeff 0).coeff ((n - s : ℕ) : ℤ) *
              b.repr (b a₀ * b j) l :=
          fun l => repr_tm_mul_basis Y b D energy p u t ht (n - s) (hms s hs) l j
        exact Finset.sum_congr rfl fun l _ => by rw [key l]
      have hexpand : ∀ (l : J) (q : ℕ),
          (∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
            HahnSeries.C (b.repr (b a₀ * b j) l)).coeff ((q : ℕ) : ℤ) =
          ∑ a₀ : J, (((u a₀).coeff 0).coeff 0).coeff ((q : ℕ) : ℤ) *
            b.repr (b a₀ * b j) l := by
        intro l q
        have hcoeff : (∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
            HahnSeries.C (b.repr (b a₀ * b j) l)).coeff ((q : ℕ) : ℤ) =
            ∑ a₀ : J, (((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j) l)).coeff ((q : ℕ) : ℤ) :=
          map_sum (HahnSeries.coeff.addMonoidHom ((q : ℕ) : ℤ)) _ _
        rw [hcoeff]
        exact Finset.sum_congr rfl fun a₀ _ => HahnSeries.coeff_mul_single_zero
      have hLHS : b.repr (descS t (a + 1) n * b j) i =
          ∑ s ∈ Finset.range n, ∑ l, b.repr (descS t a s * b l) i *
            ∑ a₀, (((u a₀).coeff 0).coeff 0).coeff ((n - s : ℕ) : ℤ) *
              b.repr (b a₀ * b j) l := by
        rw [descS_succ, Finset.sum_mul]
        have hcoeff : b.repr (∑ s ∈ Finset.range (n + 1),
            descS t a s * t (n - s) * b j) =
            ∑ s ∈ Finset.range (n + 1), b.repr (descS t a s * t (n - s) * b j) :=
          map_sum b.repr.toLinearMap _ _
        rw [hcoeff, Finset.sum_range_succ,
          Nat.sub_self, ht0, mul_zero, zero_mul, map_zero, add_zero, Finset.sum_apply' i]
        exact Finset.sum_congr rfl hsum2'
      have hRHS : (((Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
          HahnSeries.C (b.repr (b a₀ * b j') i')) ^ (a + 1)) i j).coeff ((n : ℕ) : ℤ) =
          ∑ l, ∑ s ∈ Finset.range n,
            (((Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j') i')) ^ a) i l).coeff (s : ℤ) *
            ∑ a₀ : J, (((u a₀).coeff 0).coeff 0).coeff ((n - s : ℕ) : ℤ) *
              b.repr (b a₀ * b j) l := by
        rw [pow_succ, Matrix.mul_apply]
        have hcoeff : (∑ l, ((Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j') i')) ^ a) i l *
            (Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j') i')) l j).coeff ((n : ℕ) : ℤ) =
            ∑ l, (((Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j') i')) ^ a) i l *
            (Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j') i')) l j).coeff ((n : ℕ) : ℤ) :=
          map_sum (HahnSeries.coeff.addMonoidHom ((n : ℕ) : ℤ)) _ _
        rw [hcoeff]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.of_apply, laurent_coeff_mul_eq_range _ _
          (fun s hs => cup_pow_coeff_eq_zero_of_lt Y b D energy p u hu i l a s (by omega))
          (fun s hs => cup_entry_coeff_eq_zero Y b D energy p u hu l j s (le_of_lt hs)) n,
          Finset.sum_range_succ, Nat.sub_self,
          show (((0 : ℕ) : ℤ)) = (0 : ℤ) from rfl]
        have hz : (∑ a : J, ((u a).coeff 0).coeff 0 *
            HahnSeries.C (b.repr (b a * b j) l)).coeff (0 : ℤ) = 0 :=
          cup_entry_coeff_eq_zero Y b D energy p u hu l j 0 (le_refl 0)
        rw [hz, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hexpand l (n - s)]
      have hAB : (∑ s ∈ Finset.range n, ∑ l, b.repr (descS t a s * b l) i *
            ∑ a₀, (((u a₀).coeff 0).coeff 0).coeff ((n - s : ℕ) : ℤ) *
              b.repr (b a₀ * b j) l) =
          ∑ l, ∑ s ∈ Finset.range n,
            (((Matrix.of fun i' j' : J => ∑ a₀ : J, ((u a₀).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a₀ * b j') i')) ^ a) i l).coeff (s : ℤ) *
            ∑ a₀ : J, (((u a₀).coeff 0).coeff 0).coeff ((n - s : ℕ) : ℤ) *
              b.repr (b a₀ * b j) l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by rw [ih l s]
      rw [hLHS, hRHS]
      exact hAB

/-- At the trivial bulk monomial and at exponent zero, the cohomology element `τ (0, k) 0`
of the descendant family is carried by a single graded piece: there is an even `q` such that it
is the inclusion of one element of the `q`-th graded piece.

This is the hypothesis `hτe` of `ordinaryFourierSolutionValue_zero_exponent_exp_coeff`, with
`τ` unfolded through `isDescendantCoefficientFamily_iff`. -/
private theorem tau_origin_mem_single_piece
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (D : AddSubmonoid Λ) (p : K → ZMod 2) (energy : D →+ ℝ)
    (u : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hdeg : ∀ k, ∃ q, Even q ∧ ∀ a, (((u a).coeff 0).coeff 0).coeff k ≠ 0 → δ a = q)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D) (h00 : exponent 0 = 0)
    (k : ℤ) :
    ∃ q : ℕ, Even q ∧
      ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
        (fun l m => if h : l.1 ∈ D then ∑ a,
            (((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2 • b a else 0) (0, k) 0 =
          DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) q x := by
  classical
  have hD0 : (0 : Λ) ∈ D := by
    have h := hexpD 0
    rwa [h00] at h
  obtain ⟨q, hqeven, hq⟩ := hdeg k
  set M' := fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) with hM'
  refine ⟨q, hqeven, DirectSum.component (R := ℂ) (ι := ℕ) (M := M') q
    (∑ a, (((u a).coeff ⟨0, hD0⟩).coeff 0).coeff k • b a), ?_⟩
  have hτeq : ((fun l m => if h : l.1 ∈ D then ∑ a,
        (((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2 • b a else 0) (0, k) 0) =
      ∑ a, (((u a).coeff ⟨0, hD0⟩).coeff 0).coeff k • b a := by
    show (if h : (0 : Λ) ∈ D then ∑ a,
        (((u a).coeff ⟨0, h⟩).coeff 0).coeff k • b a else 0) = _
    rw [dite_eq_left hD0]
  rw [hτeq]
  apply DirectSum.ext_component (R := ℂ)
  intro r
  by_cases hr : r = q
  · subst hr
    show DirectSum.component ℂ ℕ _ _ _ =
      DirectSum.component ℂ ℕ M' _ (DirectSum.lof ℂ ℕ M' _ _)
    rw [DirectSum.component.of, dite_eq_left rfl]
  · show DirectSum.component ℂ ℕ _ _ _ =
      DirectSum.component ℂ ℕ M' _ (DirectSum.lof ℂ ℕ M' _ _)
    rw [DirectSum.component.of, dite_eq_right (fun h : q = r => hr h.symm)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul]
    by_cases hc : (((u a).coeff ⟨0, hD0⟩).coeff 0).coeff k = 0
    · rw [hc, zero_smul]
    · have hδ : δ a = q := hq a hc
      obtain ⟨y, hy⟩ := hb a
      rw [hy]
      show _ • DirectSum.component ℂ ℕ M' _ (DirectSum.lof ℂ ℕ M' _ _) = 0
      rw [DirectSum.component.of]
      have hnr : ¬ δ a = r := by
        intro h
        exact hr (h.symm.trans hδ)
      rw [dite_eq_right hnr, smul_zero]

/-- `LP.C x * LP.T p * LP.C y = LP.C (x * y) * LP.T p`. -/
private theorem C_mul_T_mul_C {H : Type*} [Ring H] (x y : H) (p : ℤ) :
    (LaurentPolynomial.C x * LaurentPolynomial.T p) * LaurentPolynomial.C y =
      LaurentPolynomial.C (x * y) * LaurentPolynomial.T p := by
  have hTC := (LaurentPolynomial.commute_T p (LaurentPolynomial.C y)).eq
  calc (LaurentPolynomial.C x * LaurentPolynomial.T p) * LaurentPolynomial.C y
      = LaurentPolynomial.C x * (LaurentPolynomial.T p * LaurentPolynomial.C y) :=
        mul_assoc _ _ _
    _ = LaurentPolynomial.C x * (LaurentPolynomial.C y * LaurentPolynomial.T p) := by rw [hTC]
    _ = (LaurentPolynomial.C x * LaurentPolynomial.C y) * LaurentPolynomial.T p :=
        (mul_assoc _ _ _).symm
    _ = LaurentPolynomial.C (x * y) * LaurentPolynomial.T p := by rw [← map_mul]

/-- The coefficients of `ofPowerSeries` at negative exponents vanish. -/
private theorem ofPowerSeries_coeff_neg {R : Type*} [Semiring R] (u : PowerSeries R) (K : ℤ)
    (hK : K < 0) : (HahnSeries.ofPowerSeries ℤ R u).coeff K = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_notin_image_support (fun ⟨n, _, hn⟩ => by
    have h1 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have h2 : ((n : ℤ)) = K := hn
    omega)

/-- Right multiplication by `LaurentPolynomial.C` scales coefficients. -/
private theorem coeff_mul_C_eq {H : Type*} [Semiring H] (A : LaurentPolynomial H) (y : H) (z : ℤ) :
    (A * LaurentPolynomial.C y).coeff z = A.coeff z * y := by
  rw [← LaurentPolynomial.single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero A y z

/-- The negative-matrix power inherits the coefficient bound: if `P ^ a` vanishes below
degree `a` then so does `(-P) ^ a`. -/
private theorem neg_pow_coeff_eq_zero_of_lt {J : Type} [Fintype J] [DecidableEq J]
    (P : Matrix J J (LaurentSeries ℂ))
    (hvz : ∀ (a : ℕ) (i j : J) (r : ℤ), r < (a : ℤ) → ((P ^ a) i j).coeff r = 0)
    (a : ℕ) (i j : J) (r : ℤ) (hr : r < (a : ℤ)) :
    (((-P) ^ a) i j).coeff r = 0 := by
  rw [neg_matrix_pow P a, Matrix.smul_apply, HahnSeries.coeff_smul, hvz a i j r hr, smul_zero]

/-- Coefficients of `ofPowerSeries` of the truncated exponential of `P`: for a matrix `P`
whose `a`-th power vanishes below degree `a`, the `(K, z)`-coefficient of the Laurent series
associated to the series `∑ a, P^a T^{-a} / a!` is the factorial-weighted coefficient. -/
private theorem ofPowerSeries_expMat_coeff {J : Type} [Fintype J] [DecidableEq J]
    (P : Matrix J J (LaurentSeries ℂ))
    (hvz : ∀ (a : ℕ) (i j : J) (r : ℤ), r < (a : ℤ) → ((P ^ a) i j).coeff r = 0)
    (i j : J) (K : ℤ) (z : ℤ) :
    ((HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ)
        (PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
          LaurentPolynomial.C ((((P ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
            LaurentPolynomial.T (-(a : ℤ)))).coeff K).coeff z =
      if _hK : 0 ≤ K then
        if z ≤ 0 then ((-z).toNat.factorial : ℂ)⁻¹ * ((P ^ (-z).toNat) i j).coeff K
        else 0
      else 0 := by
  classical
  by_cases hK : 0 ≤ K
  · rw [dite_eq_left hK]
    have hK' : ((K.toNat : ℤ)) = K := Int.toNat_of_nonneg hK
    rw [← hK', HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hz : z ≤ 0
    · rw [ite_eq_left hz]
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = -(t : ℤ) := ⟨(-z).toNat, by
        have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -z by omega)
        omega⟩
      simp only [Int.neg_neg, Int.toNat_natCast]
      by_cases hle : t ≤ K.toNat
      · rw [Finset.sum_eq_single t]
        · rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_left rfl]
          ring
        · intro a _ hne
          rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_right (by omega : ¬ -(a:ℤ) = -(t:ℤ))]
        · intro hmem
          rw [Finset.mem_range] at hmem
          omega
      · have h0 : ((P ^ t) i j).coeff ((K.toNat : ℤ)) = 0 := by
          apply hvz
          have hlt : K.toNat < t := by omega
          exact_mod_cast hlt
        rw [h0, mul_zero]
        apply Finset.sum_eq_zero
        intro a ha
        rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_right (by
          intro h
          have ha' : a ≤ K.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hta : t < a := by omega
          have h2 : (t : ℤ) < (a : ℤ) := by exact_mod_cast hta
          omega)]
    · rw [ite_eq_right hz]
      apply Finset.sum_eq_zero
      intro a _
      rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_right (by omega : ¬ -(a:ℤ) = z)]
  · rw [dite_eq_right hK, ofPowerSeries_coeff_neg _ _ (by omega)]
    rfl

/-- The `(K, z)`-coefficient of `((M i j).coeff 0).coeff 0` for the descendant matrix at the
origin: for `K ≥ 0` it is the `K`-th coefficient of the `T`-monomial in the exponential
series of the cup matrix; it vanishes for `K < 0` and for `z > 0`. This is the coefficient
form of the `ordinaryFourierSolutionValue_zero_exponent_exp_coeff` formula. -/
private theorem descendantMatrixEvaluation_coeff_eq_cup_pow
    {J KI Λ : Type} [Fintype J] [LinearOrder KI] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : KI → ℤ)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (hpos : ∀ x : D, x ≠ 0 → 0 < energy x)
    (p : KI → ZMod 2)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (h00 : exponent 0 = 0) (h0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (u : J → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (δ : J → ℕ)
    (hdeg : ∀ k, ∃ q, Even q ∧ ∀ a, (((u a).coeff 0).coeff 0).coeff k ≠ 0 → δ a = q)
    (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (M : Matrix J J (TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ)))) D energy))
    (hM : IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M)
    (i j : J) (K z : ℤ) :
    ((((M i j).coeff 0).coeff 0).coeff K).coeff z =
      if _hK : 0 ≤ K then
        if z ≤ 0 then ((-z).toNat.factorial : ℂ)⁻¹ *
          (((Matrix.of fun i' j' : J => ∑ a : J, ((u a).coeff 0).coeff 0 *
            HahnSeries.C (b.repr (b a * b j') i')) ^ (-z).toNat) i j).coeff K
        else 0
      else 0 := by
  classical
  have hD0 : (0 : Λ) ∈ D := by
    have h := hexpD 0
    rwa [h00] at h
  have hCD : ∀ x ∈ D, ∀ y ∈ D, x + y = 0 → x = 0 ∧ y = 0 := by
    intro x hx y hy hxy
    have hsum : (⟨x, hx⟩ : D) + ⟨y, hy⟩ = 0 := Subtype.ext hxy
    have he : energy ⟨x, hx⟩ + energy ⟨y, hy⟩ = 0 := by
      rw [← map_add, hsum, map_zero]
    have h1 : 0 ≤ energy ⟨x, hx⟩ := by
      by_cases hx0 : (⟨x, hx⟩ : D) = 0
      · rw [hx0, map_zero]
      · exact (hpos ⟨x, hx⟩ hx0).le
    have h2 : 0 ≤ energy ⟨y, hy⟩ := by
      by_cases hy0 : (⟨y, hy⟩ : D) = 0
      · rw [hy0, map_zero]
      · exact (hpos ⟨y, hy⟩ hy0).le
    have e1 : energy ⟨x, hx⟩ = 0 := by linarith
    have e2 : energy ⟨y, hy⟩ = 0 := by linarith
    have hx0 : x = 0 := by
      by_contra h
      have hne : (⟨x, hx⟩ : D) ≠ 0 := fun hh => h (congrArg Subtype.val hh)
      have := hpos ⟨x, hx⟩ hne
      rw [e1] at this
      exact lt_irrefl 0 this
    have hy0 : y = 0 := by
      by_contra h
      have hne : (⟨y, hy⟩ : D) ≠ 0 := fun hh => h (congrArg Subtype.val hh)
      have := hpos ⟨y, hy⟩ hne
      rw [e2] at this
      exact lt_irrefl 0 this
    exact ⟨hx0, hy0⟩
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hM
  obtain ⟨δM, _hbM, hfamily⟩ := hM
  specialize hfamily j
  have hτ : ∀ (l : Λ × ℤ) (m : KI →₀ ℕ), l.1 ∉ D →
      (if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
        else (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) = 0 := by
    intro l m hl
    rw [dite_eq_right hl]
  have hτ0 : ∀ k : ℤ, k ≤ 0 →
      (fun (l : Λ × ℤ) (m : KI →₀ ℕ) => if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
        else 0) (0, k) 0 = 0 := by
    intro k hk
    dsimp only
    rw [dite_eq_left hD0]
    show ∑ a, ((((u a).coeff 0).coeff 0).coeff k) • b a = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hu a k hk, zero_smul]
  have hv : ∀ (l : Λ × ℤ) (m : KI →₀ ℕ), l.1 ∉ D →
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) l m = 0 := by
    intro l m hl
    show (if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) = 0
    rw [ite_eq_right (by
      rintro ⟨rfl, _⟩
      exact hl hD0)]
  have hvK : ∀ k : ℤ, k < 0 →
      (if ((0 : Λ), k) = 0 ∧ (0 : KI →₀ ℕ) = 0 then Polynomial.C (b j) else 0) = 0 := by
    intro k hk
    rw [ite_eq_right (by
      rintro ⟨h1, _⟩
      have h2 : k = 0 := congrArg Prod.snd h1
      omega)]
  have hV : ∀ K₀ : ℤ, (HahnSeries.single 0 (LaurentPolynomial.C (b j))).coeff K₀ =
      Polynomial.toLaurent
        (if ((0 : Λ), K₀) = 0 ∧ (0 : KI →₀ ℕ) = 0 then Polynomial.C (b j) else 0) := by
    intro K₀
    by_cases hK₀ : K₀ = 0
    · subst hK₀
      rw [HahnSeries.coeff_single_same]
      simp
    · rw [HahnSeries.coeff_single_of_ne hK₀]
      simp [hK₀]
  have hτe := fun k => tau_origin_mem_single_piece Y b δ hb D p energy u hdeg exponent hexpD h00 k
  have hfamily' : OrdinaryFourierSolutionValue Y degree exponent character
      (fun (l : Λ × ℤ) (m : KI →₀ ℕ) => if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
        else 0)
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)
      (fun (l : Λ × ℤ) (m : KI →₀ ℕ) (z : ℤ) => if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δM i) *
        ((((M i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i else 0) := hfamily
  have hodd : TauCeti.oddDegree p (0 : KI →₀ ℕ) = 0 := by simp [TauCeti.oddDegree_apply]
  have hL : (if h : (0, K).1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p 0 * δM i) *
        ((((M i j).coeff ⟨(0, K).1, h⟩).coeff 0).coeff (0, K).2).coeff z) • b i else 0) =
      ∑ i', ((((M i' j).coeff 0).coeff 0).coeff K).coeff z • b i' := by
    show (if h : (0 : Λ) ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p 0 * δM i) *
        ((((M i j).coeff ⟨0, h⟩).coeff 0).coeff K).coeff z) • b i else 0) = _
    rw [dite_eq_left hD0]
    refine Finset.sum_congr rfl fun i' _ => ?_
    show ((-1 : ℂ) ^ (TauCeti.oddDegree p (0 : KI →₀ ℕ) * δM i') *
        ((((M i' j).coeff ⟨0, hD0⟩).coeff 0).coeff K).coeff z) • b i' =
      ((((M i' j).coeff 0).coeff 0).coeff K).coeff z • b i'
    rw [hodd, zero_mul, pow_zero, one_mul]
    rfl
  have hreprL : b.repr (∑ i', ((((M i' j).coeff 0).coeff 0).coeff K).coeff z • b i') i =
      ((((M i j).coeff 0).coeff 0).coeff K).coeff z := by
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i', b.repr (((((M i' j).coeff 0).coeff 0).coeff K).coeff z • b i') i =
        (if i' = i then ((((M i' j).coeff 0).coeff 0).coeff K).coeff z else 0) := by
      intro i'
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
      by_cases h : i' = i
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl (fun i' _ => hterm i'), Finset.sum_ite_eq' Finset.univ i
      (fun i' => ((((M i' j).coeff 0).coeff 0).coeff K).coeff z),
      ite_eq_left (Finset.mem_univ i)]
  have hA := ordinaryFourierSolutionValue_zero_exponent_exp_coeff Y degree D hCD exponent
    hexpD h00 h0 character hc
      (fun (l : Λ × ℤ) (m : KI →₀ ℕ) => if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
        else 0)
      hτ hτ0
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)
      hv
      (fun (l : Λ × ℤ) (m : KI →₀ ℕ) (z : ℤ) => if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δM i) *
        ((((M i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i else 0)
      hfamily' hτe 0 hvK
      (HahnSeries.single 0 (LaurentPolynomial.C (b j))) hV
  have h1 := congrArg (fun x => b.repr x i) (hA K z)
  rw [hL, hreprL] at h1
  rw [h1]
  set E' : PowerSeries (LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint Y.over) ℂ)) :=
    PowerSeries.mk fun k : ℕ => ∑ a ∈ Finset.range (k + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k
        ((PowerSeries.mk fun k => LaurentPolynomial.C ((fun (l : Λ × ℤ) (m : KI →₀ ℕ) => (if h : l.1 ∈ D then ∑ a₀, ((((u a₀).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a₀ else 0)) (0, (k : ℤ)) 0) *
            LaurentPolynomial.T (-1)) ^ a)
    with hE'def
  by_cases hK : 0 ≤ K
  · rw [dite_eq_left hK]
    have hK2 : ((K.toNat : ℤ)) = K := Int.toNat_of_nonneg hK
    rw [HahnSeries.coeff_mul_single_zero, coeff_mul_C_eq]
    have hXK : (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial (OrdinaryCohomologyRing
        (ComplexPoint Y.over) ℂ)) E').coeff K = PowerSeries.coeff K.toNat E' := by
      conv_lhs => arg 2; rw [← Int.toNat_of_nonneg hK]
      exact HahnSeries.ofPowerSeries_apply_coeff E' K.toNat
    rw [hXK]
    simp only [hE'def]
    rw [PowerSeries.coeff_mk]
    have hce : ∀ a k' : ℕ, PowerSeries.coeff k'
        ((PowerSeries.mk fun k => LaurentPolynomial.C ((fun (l : Λ × ℤ) (m : KI →₀ ℕ) => (if h : l.1 ∈ D then ∑ a₀, ((((u a₀).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a₀ else 0)) (0, (k : ℤ)) 0) *
            LaurentPolynomial.T (-1)) ^ a) =
        LaurentPolynomial.C (descS (fun k : ℕ => if h : (0 : Λ) ∈ D then ∑ a₀, ((((u a₀).coeff ⟨0, h⟩).coeff 0).coeff (k : ℤ)) • b a₀ else 0) a k') *
          LaurentPolynomial.T (-(a : ℤ)) :=
      fun a k' => coeff_pow_Tmk _ a k'
    simp only [hce]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ a : ℕ, b.repr (((↑a.factorial : ℂ)⁻¹ • (LaurentPolynomial.C (descS (fun k : ℕ => if h : (0 : Λ) ∈ D then ∑ a₀, ((((u a₀).coeff ⟨0, h⟩).coeff 0).coeff (k : ℤ)) • b a₀ else 0) a K.toNat) * LaurentPolynomial.T (-(a : ℤ))).coeff z) * b j) i =
        (if -(a : ℤ) = z then (↑a.factorial : ℂ)⁻¹ * b.repr ((descS (fun k : ℕ => if h : (0 : Λ) ∈ D then ∑ a₀, ((((u a₀).coeff ⟨0, h⟩).coeff 0).coeff (k : ℤ)) • b a₀ else 0) a K.toNat) * b j) i else 0) := by
      intro a
      rw [LaurentPolynomial.coeff_C_mul_T]
      by_cases h : -(a : ℤ) = z
      · rw [ite_eq_left h, ite_eq_left h, smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
      · rw [ite_eq_right h, ite_eq_right h, smul_zero, zero_mul, map_zero, Finsupp.zero_apply]
    conv_lhs =>
      arg 2; ext a
      rw [hterm a]

    by_cases hz : z ≤ 0
    · rw [ite_eq_left hz]
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = -(t : ℤ) := ⟨(-z).toNat, by
        have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -z by omega)
        omega⟩
      simp only [Int.neg_neg, Int.toNat_natCast]
      by_cases hle : t ≤ K.toNat
      · rw [Finset.sum_eq_single t]
        · rw [ite_eq_left rfl]
          have hcup := cup_pow_coeff_eq_repr_descS Y b D energy p u hu
            (fun k : ℕ => if h : (0 : Λ) ∈ D then ∑ a₀, ((((u a₀).coeff ⟨0, h⟩).coeff 0).coeff (k : ℤ)) • b a₀ else 0)
            (by
              show (if h : (0 : Λ) ∈ D then ∑ a₀, ((((u a₀).coeff ⟨0, h⟩).coeff 0).coeff
                  ((0 : ℕ) : ℤ)) • b a₀ else 0) = 0
              rw [dite_eq_left hD0, Finset.sum_eq_zero fun a₀ _ => ?_]
              show ((((u a₀).coeff (0 : D)).coeff (0 : KI →₀ ℕ)).coeff (0 : ℤ)) • b a₀ = 0
              rw [hu a₀ 0 (le_refl 0), zero_smul])
            (by
              intro m hm l
              show b.repr ((if h : (0 : Λ) ∈ D then ∑ a₀,
                  ((((u a₀).coeff ⟨0, h⟩).coeff 0).coeff ((m : ℕ) : ℤ)) • b a₀ else 0)) l = _
              rw [dite_eq_left hD0, map_sum]
              have hterm : ∀ a₀, b.repr
                  ((((u a₀).coeff ⟨0, hD0⟩).coeff 0).coeff ((m : ℕ) : ℤ) • b a₀) l =
                  if a₀ = l then (((u a₀).coeff ⟨0, hD0⟩).coeff 0).coeff ((m : ℕ) : ℤ) else 0 := by
                intro a₀
                rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
                by_cases h : a₀ = l
                · rw [ite_eq_left h, ite_eq_left h, mul_one]
                · rw [ite_eq_right h, ite_eq_right h, mul_zero]
              rw [Finsupp.finsetSum_apply]
              conv_lhs => arg 2; ext a₀; rw [hterm a₀]
              rw [Finset.sum_ite_eq' Finset.univ l
                (fun a₀ => (((u a₀).coeff ⟨0, hD0⟩).coeff 0).coeff ((m : ℕ) : ℤ)),
                ite_eq_left (Finset.mem_univ l)]
              rfl)
            i j t K.toNat
          rw [hcup]
          rw [hK2]
        · intro a _ hne
          rw [ite_eq_right (by omega : ¬ -(a : ℤ) = -(t : ℤ))]
        · intro hmem
          rw [Finset.mem_range] at hmem
          omega
      · have h0 : (((Matrix.of fun i' j' : J => ∑ a : J, ((u a).coeff 0).coeff 0 *
            HahnSeries.C (b.repr (b a * b j') i')) ^ t) i j).coeff K = 0 := by
          rw [← hK2]
          exact cup_pow_coeff_eq_zero_of_lt Y b D energy p u hu i j t _ (by
            have : (K.toNat : ℤ) < (t : ℤ) := by exact_mod_cast (by omega : K.toNat < t)
            exact this)
        rw [h0, mul_zero]
        apply Finset.sum_eq_zero
        intro a ha
        rw [ite_eq_right (by
          intro h
          have ha' : a ≤ K.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          omega)]
    · rw [ite_eq_right hz]
      apply Finset.sum_eq_zero
      intro a _
      rw [ite_eq_right (by omega : ¬ -(a : ℤ) = z)]
  · rw [dite_eq_right hK]
    rw [HahnSeries.coeff_mul_single_zero]
    rw [ofPowerSeries_coeff_neg _ K (by omega), zero_mul]
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero, Finsupp.zero_apply]

/-- Reindexing a sum over `Icc a c` (with `a ≤ c`) as a sum over `range (c - a + 1)`. -/
private theorem sum_Icc_eq_range' {M : Type*} [AddCommMonoid M] {a c : ℕ} (hac : a ≤ c)
    (F : ℕ → M) :
    ∑ s ∈ Finset.Icc a c, F s = ∑ u ∈ Finset.range (c - a + 1), F (a + u) := by
  refine Finset.sum_bij (fun s _ => s - a) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  · intro s₁ hs₁ s₂ hs₂ h
    rw [Finset.mem_Icc] at hs₁ hs₂
    omega
  · intro u hu
    rw [Finset.mem_range] at hu
    refine ⟨a + u, Finset.mem_Icc.mpr ⟨Nat.le_add_right a u, by omega⟩, ?_⟩
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    show F s = F (a + (s - a))
    rw [Nat.add_sub_cancel' (by omega)]

/-- Swapping a triangular double sum: outer index `s` ranges over `range (N + 1)` and the inner
index `a` over `range (s + 1)`; equivalently `a` ranges over `range (N + 1)` and `s` over
`Icc a N`. -/
private theorem sum_range_Icc_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ s ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (s + 1), F s a =
      ∑ a ∈ Finset.range (N + 1), ∑ s ∈ Finset.Icc a N, F s a := by
  rw [Finset.sum_sigma' (Finset.range (N + 1)) (fun s => Finset.range (s + 1)) F,
      Finset.sum_sigma' (Finset.range (N + 1)) (fun a => Finset.Icc a N)
        (fun a s => F s a)]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s, a⟩ hx
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_range] at h1
    rw [Finset.mem_range] at h2
    have hst : s < N + 1 := h1
    have hsa : a < s + 1 := h2
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · show a ∈ Finset.range (N + 1)
      rw [Finset.mem_range]; omega
    · show s ∈ Finset.Icc a N
      rw [Finset.mem_Icc]; omega
  · rintro ⟨s₁, a₁⟩ hx₁ ⟨s₂, a₂⟩ hx₂ h
    have h' : (⟨a₁, s₁⟩ : Σ _ : ℕ, ℕ) = ⟨a₂, s₂⟩ := h
    have hf : a₁ = a₂ := congrArg Sigma.fst h'
    have hs : s₁ = s₂ := congrArg Sigma.snd h'
    subst hf
    subst hs
    rfl
  · rintro ⟨a, s⟩ hy
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hy
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Icc] at h2
    have hlt : a < N + 1 := h1
    have hic : s ≤ N ∧ a ≤ s := ⟨h2.2, h2.1⟩
    refine ⟨⟨s, a⟩, ?_, rfl⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · show s ∈ Finset.range (N + 1)
      rw [Finset.mem_range]; omega
    · show a ∈ Finset.range (s + 1)
      rw [Finset.mem_range]; omega
  · intro x hx
    rfl

/-- Swapping a sum over `s ∈ Icc a N` of sums over `b ∈ range (N - s + 1)` with the sum over
`b ∈ range (N - a + 1)` of sums over `s ∈ Icc a (N - b)`. -/
private theorem sum_Icc_range_split {M : Type*} [AddCommMonoid M] (a N : ℕ) (F : ℕ → ℕ → M) :
    ∑ s ∈ Finset.Icc a N, ∑ b ∈ Finset.range (N - s + 1), F s b =
      ∑ b ∈ Finset.range (N - a + 1), ∑ s ∈ Finset.Icc a (N - b), F s b := by
  rw [Finset.sum_sigma' (Finset.Icc a N) (fun s => Finset.range (N - s + 1)) F,
      Finset.sum_sigma' (Finset.range (N - a + 1)) (fun b => Finset.Icc a (N - b))
        (fun b s => F s b)]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s, b⟩ hx
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_Icc] at h1
    rw [Finset.mem_range] at h2
    have hic : s ≤ N ∧ a ≤ s := ⟨h1.2, h1.1⟩
    have hlt : b < N - s + 1 := h2
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · show b ∈ Finset.range (N - a + 1)
      rw [Finset.mem_range]; omega
    · show s ∈ Finset.Icc a (N - b)
      rw [Finset.mem_Icc]; omega
  · rintro ⟨s₁, b₁⟩ hx₁ ⟨s₂, b₂⟩ hx₂ h
    have h' : (⟨b₁, s₁⟩ : Σ _ : ℕ, ℕ) = ⟨b₂, s₂⟩ := h
    have hf : b₁ = b₂ := congrArg Sigma.fst h'
    have hs : s₁ = s₂ := congrArg Sigma.snd h'
    subst hf
    subst hs
    rfl
  · rintro ⟨b, s⟩ hy
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hy
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Icc] at h2
    have hlt : b < N - a + 1 := h1
    have hic : s ≤ N - b ∧ a ≤ s := ⟨h2.2, h2.1⟩
    refine ⟨⟨s, b⟩, ?_, rfl⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · show s ∈ Finset.Icc a N
      rw [Finset.mem_Icc]; omega
    · show b ∈ Finset.range (N - s + 1)
      rw [Finset.mem_range]; omega
  · intro x hx
    rfl

/-- Regrouping a triangular sum by the outer index: `a ≤ N`, `b ≤ N - a` is reparametrized by
`m := a + b` and `a`. -/
private theorem sum_range_tri {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1), F a b =
      ∑ m ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (m + 1), F a (m - a) := by
  rw [Finset.sum_sigma' (Finset.range (N + 1)) (fun a => Finset.range (N - a + 1)) F,
      Finset.sum_sigma' (Finset.range (N + 1)) (fun m => Finset.range (m + 1))
        (fun m a => F a (m - a))]
  refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_range] at h1
    rw [Finset.mem_range] at h2
    have hlt1 : a < N + 1 := h1
    have hlt2 : b < N - a + 1 := h2
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · show a + b ∈ Finset.range (N + 1)
      rw [Finset.mem_range]; omega
    · show a ∈ Finset.range (a + b + 1)
      rw [Finset.mem_range]; omega
  · rintro ⟨a₁, b₁⟩ hx₁ ⟨a₂, b₂⟩ hx₂ h
    have h' : (⟨a₁ + b₁, a₁⟩ : Σ _ : ℕ, ℕ) = ⟨a₂ + b₂, a₂⟩ := h
    have hf : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst h'
    have hs : a₁ = a₂ := congrArg Sigma.snd h'
    subst hs
    have hb : b₁ = b₂ := by omega
    subst hb
    rfl
  · rintro ⟨m, a⟩ hy
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hy
    rw [Finset.mem_range] at h1
    rw [Finset.mem_range] at h2
    have hlt1 : m < N + 1 := h1
    have hlt2 : a < m + 1 := h2
    refine ⟨⟨a, m - a⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · show a ∈ Finset.range (N + 1)
        rw [Finset.mem_range]; omega
      · show m - a ∈ Finset.range (N - a + 1)
        rw [Finset.mem_range]; omega
    · show (⟨a + (m - a), a⟩ : Σ _ : ℕ, ℕ) = ⟨m, a⟩
      rw [Nat.add_sub_cancel' (by omega : a ≤ m)]
  · rintro ⟨a, b⟩ hx
    show F a b = F a (a + b - a)
    congr 1
    omega

/-- The binomial collapse of the truncated exponential product, with the sign on the first
factor. -/
private theorem antidiagonal_inv_factorial_neg_one' {m : ℕ} :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (-1 : ℂ) ^ p.1 * ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) =
        if m = 0 then 1 else 0 := by
  have hbin : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((-1 : ℂ) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
          ((1 : ℂ) ^ ab.2 * (ab.2.factorial : ℂ)⁻¹)) =
        ((-1 : ℂ) + (1 : ℂ)) ^ m * (m.factorial : ℂ)⁻¹ := by
    rw [(Commute.all (-1 : ℂ) 1).add_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab' : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    subst hab'
    have h1 : ((ab.1 + ab.2).choose ab.1 : ℂ) * (ab.1.factorial : ℂ) *
        (ab.2.factorial : ℂ) = ((ab.1 + ab.2).factorial : ℂ) := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial ab.1 ab.2
    have h2 : (ab.1.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.1.factorial_ne_zero
    have h3 : (ab.2.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.2.factorial_ne_zero
    have h4 : ((ab.1 + ab.2).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (ab.1 + ab.2).factorial_ne_zero
    have hchoose : ((ab.1 + ab.2).choose ab.1 : ℂ) =
        ((ab.1 + ab.2).factorial : ℂ) / ((ab.1.factorial : ℂ) * (ab.2.factorial : ℂ)) := by
      rw [eq_div_iff (mul_ne_zero h2 h3), ← mul_assoc]
      exact h1
    rw [nsmul_eq_mul, hchoose, one_pow]
    field_simp
  calc
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (-1 : ℂ) ^ p.1 * ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹)
      = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((-1 : ℂ) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
            ((1 : ℂ) ^ ab.2 * (ab.2.factorial : ℂ)⁻¹) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [one_pow]
          ring
    _ = ((-1 : ℂ) + (1 : ℂ)) ^ m * (m.factorial : ℂ)⁻¹ := hbin
    _ = if m = 0 then 1 else 0 := by
          by_cases hm : m = 0
          · subst hm; norm_num
          · rw [show (-1 : ℂ) + (1 : ℂ) = 0 by ring, zero_pow hm, zero_mul,
              ite_eq_right hm]

/-- The truncated exponential of a valuation-positive matrix times the truncated exponential of
its negative is the identity. -/
private theorem expMat_mul_expMat_neg_eq_one {J : Type} [Fintype J]
    (Q : Matrix J J (LaurentSeries ℂ))
    (hvz : ∀ (a : ℕ) (i j : J) (r : ℤ), r < (a : ℤ) → ((Q ^ a) i j).coeff r = 0) :
    (Matrix.of fun i j => PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
        LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
          LaurentPolynomial.T (-(a : ℤ))) *
      (Matrix.of fun i j => PowerSeries.mk fun n => ∑ b ∈ Finset.range (n + 1),
          LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
            LaurentPolynomial.T (-(b : ℤ))) = 1 := by
  classical
  have hnegvz : ∀ (a : ℕ) (i j : J) (r : ℤ), r < (a : ℤ) → (((-Q) ^ a) i j).coeff r = 0 :=
    fun a i j r hr => neg_pow_coeff_eq_zero_of_lt Q hvz a i j r hr
  have hAents : ∀ (i j : J) (n : ℕ),
      ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
          LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
            LaurentPolynomial.T (-(a : ℤ))) i j).coeff n =
        ∑ a ∈ Finset.range (n + 1),
          LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
            LaurentPolynomial.T (-(a : ℤ)) := fun i j n => by
    rw [Matrix.of_apply, PowerSeries.coeff_mk]
  have hBents : ∀ (i j : J) (n : ℕ),
      ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ b ∈ Finset.range (n + 1),
          LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
            LaurentPolynomial.T (-(b : ℤ))) i j).coeff n =
        ∑ b ∈ Finset.range (n + 1),
          LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
            LaurentPolynomial.T (-(b : ℤ)) := fun i j n => by
    rw [Matrix.of_apply, PowerSeries.coeff_mk]
  have hcastT : ∀ (a b : ℕ), -(a : ℤ) + -(b : ℤ) = -(((a + b : ℕ) : ℤ)) := by
    intro a b; push_cast; ring
  have hrecon : ∀ (N : ℕ) (i j : J) (l : J) (a b : ℕ), a + b ≤ N →
      ∑ s ∈ Finset.Icc a (N - b),
        ((Q ^ a) i l).coeff (s : ℤ) * (a.factorial : ℂ)⁻¹ *
          (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹ =
        (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ *
          (((Q ^ a) i l) * (((-Q) ^ b) l j)).coeff (N : ℤ) := by
    intro N i j l a b h
    have hrecon' : ∀ s ∈ Finset.Icc a (N - b),
        ((Q ^ a) i l).coeff (s : ℤ) * (a.factorial : ℂ)⁻¹ *
          (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹ =
        (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ *
          (((Q ^ a) i l).coeff (s : ℤ) * (((-Q) ^ b) l j).coeff ((N : ℤ) - (s : ℤ))) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Nat.cast_sub (by omega : s ≤ N)]
      ring
    rw [Finset.sum_congr rfl hrecon', ← Finset.mul_sum]
    have hbridge : ∑ s ∈ Finset.Icc a (N - b),
          ((Q ^ a) i l).coeff (s : ℤ) * (((-Q) ^ b) l j).coeff ((N : ℤ) - (s : ℤ)) =
        ∑ t ∈ Finset.Icc (a : ℤ) ((N : ℤ) - (b : ℤ)),
          ((Q ^ a) i l).coeff t * (((-Q) ^ b) l j).coeff ((N : ℤ) - t) := by
      have hsub : ((N - b : ℕ) : ℤ) = (N : ℤ) - (b : ℤ) := Nat.cast_sub (by omega)
      refine Finset.sum_bij (fun s _ => (s : ℤ)) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_Icc]
        have h1 : ((a : ℤ)) ≤ (s : ℤ) := by exact_mod_cast hs.1
        have h2 : (s : ℤ) ≤ ((N - b : ℕ) : ℤ) := by exact_mod_cast hs.2
        exact ⟨h1, hsub ▸ h2⟩
      · intro s₁ _ s₂ _ h
        exact Nat.cast_injective h
      · intro t ht
        rw [Finset.mem_Icc] at ht
        have h0 : (0 : ℤ) ≤ t := le_trans (by positivity) ht.1
        have hE : ((t.toNat : ℤ)) = t := Int.toNat_of_nonneg h0
        refine ⟨t.toNat, ?_, hE⟩
        rw [Finset.mem_Icc]
        have h1 : (a : ℤ) ≤ ((t.toNat : ℤ)) := hE ▸ ht.1
        have h2 : ((t.toNat : ℤ)) ≤ ((N - b : ℕ) : ℤ) := hsub ▸ (hE ▸ ht.2)
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · intro s _
        rfl
    rw [hbridge, ← laurent_coeff_mul_eq_sum ((Q ^ a) i l) (((-Q) ^ b) l j) (hvz a i l)
      (hnegvz b l j) (N : ℤ)]
  have hinner : ∀ (m : ℕ) (X : ℂ),
      ∑ a ∈ Finset.range (m + 1),
          LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ *
            ((-1 : ℂ) ^ (m - a) * X)) * LaurentPolynomial.T (-(m : ℤ)) =
        (if m = 0 then LaurentPolynomial.C X else 0) := by
    intro m X
    have hsum : ∑ a ∈ Finset.range (m + 1),
          (a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ (m - a)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (-1 : ℂ) ^ p.2 * ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) := by
      have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y : ℕ => (-1 : ℂ) ^ y * ((x.factorial : ℂ)⁻¹ * (y.factorial : ℂ)⁻¹)) m
      have hcong : ∑ a ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (m - a) * ((a.factorial : ℂ)⁻¹ *
              ((m - a).factorial : ℂ)⁻¹) =
          ∑ a ∈ Finset.range (m + 1),
            (a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (m - a) :=
        Finset.sum_congr rfl fun a _ => by ring
      exact hcong.symm.trans h.symm
    calc ∑ a ∈ Finset.range (m + 1),
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ *
              ((-1 : ℂ) ^ (m - a) * X)) * LaurentPolynomial.T (-(m : ℤ))
        = (∑ a ∈ Finset.range (m + 1),
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ *
              (-1 : ℂ) ^ (m - a))) * LaurentPolynomial.C X *
            LaurentPolynomial.T (-(m : ℤ)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [map_mul]
          ring
      _ = LaurentPolynomial.C (∑ a ∈ Finset.range (m + 1),
            (a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (m - a)) *
            LaurentPolynomial.C X * LaurentPolynomial.T (-(m : ℤ)) := by
          rw [← map_sum]
      _ = LaurentPolynomial.C (if m = 0 then (1 : ℂ) else 0) *
            LaurentPolynomial.C X * LaurentPolynomial.T (-(m : ℤ)) := by
          rw [hsum, antidiagonal_inv_factorial_neg_one]
      _ = (if m = 0 then LaurentPolynomial.C X else 0) := by
          by_cases hm : m = 0
          · subst hm
            rw [ite_eq_left rfl, ite_eq_left rfl, map_one, one_mul,
              show (-((0:ℕ) : ℤ)) = 0 by norm_num, LaurentPolynomial.T_zero, mul_one]
          · rw [ite_eq_right hm, ite_eq_right hm, map_zero, zero_mul, zero_mul]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.one_apply]
  apply PowerSeries.ext
  intro N
  have hcoeff : ∀ N,
      PowerSeries.coeff N
        (((Matrix.of fun i j => PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
            LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
              LaurentPolynomial.T (-(a : ℤ))) *
          (Matrix.of fun i j => PowerSeries.mk fun n => ∑ b ∈ Finset.range (n + 1),
            LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
              LaurentPolynomial.T (-(b : ℤ)))
        : Matrix J J (PowerSeries (LaurentPolynomial ℂ))) i j) =
      LaurentPolynomial.C (((1 : Matrix J J (LaurentSeries ℂ)) i j).coeff (N : ℤ)) := by
    intro N
    rw [Matrix.mul_apply, map_sum]
    calc ∑ l ∈ Finset.univ, PowerSeries.coeff N
            ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
                LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
                  LaurentPolynomial.T (-(a : ℤ))) i l *
              (Matrix.of fun i j => PowerSeries.mk fun n => ∑ b ∈ Finset.range (n + 1),
                LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
                  LaurentPolynomial.T (-(b : ℤ))) l j)
        = ∑ l ∈ Finset.univ, ∑ s ∈ Finset.range (N + 1),
            ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
                LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
                  LaurentPolynomial.T (-(a : ℤ))) i l).coeff s *
            ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ b ∈ Finset.range (n + 1),
                LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
                  LaurentPolynomial.T (-(b : ℤ))) l j).coeff (N - s) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b =>
                ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
                    LaurentPolynomial.C ((((Q ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
                      LaurentPolynomial.T (-(a : ℤ))) i l).coeff a *
                ((Matrix.of fun i j => PowerSeries.mk fun n => ∑ b ∈ Finset.range (n + 1),
                    LaurentPolynomial.C ((((-Q) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
                      LaurentPolynomial.T (-(b : ℤ))) l j).coeff b) N]
      _ = ∑ l ∈ Finset.univ, ∑ s ∈ Finset.range (N + 1),
            (∑ a ∈ Finset.range (s + 1),
              LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) * (a.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ))) *
            (∑ b ∈ Finset.range (N - s + 1),
              LaurentPolynomial.C ((((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) *
                  (b.factorial : ℂ)⁻¹) * LaurentPolynomial.T (-(b : ℤ))) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
          rw [hAents, hBents]
      _ = ∑ l ∈ Finset.univ, ∑ s ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (s + 1),
            ∑ b ∈ Finset.range (N - s + 1),
              (LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) * (a.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ))) *
              (LaurentPolynomial.C ((((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) *
                  (b.factorial : ℂ)⁻¹) * LaurentPolynomial.T (-(b : ℤ))) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
      _ = ∑ l ∈ Finset.univ, ∑ s ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (s + 1),
            ∑ b ∈ Finset.range (N - s + 1),
              LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) * (a.factorial : ℂ)⁻¹ *
                (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [monomial_mul]
          congr 2
          ring
      _ = ∑ l ∈ Finset.univ, ∑ a ∈ Finset.range (N + 1), ∑ s ∈ Finset.Icc a N,
            ∑ b ∈ Finset.range (N - s + 1),
              LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) * (a.factorial : ℂ)⁻¹ *
                (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          exact sum_range_Icc_swap N
            (fun s a => ∑ b ∈ Finset.range (N - s + 1),
              LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) * (a.factorial : ℂ)⁻¹ *
                (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)))
      _ = ∑ l ∈ Finset.univ, ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
            ∑ s ∈ Finset.Icc a (N - b),
              LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) * (a.factorial : ℂ)⁻¹ *
                (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
          exact sum_Icc_range_split a N
            (fun s b => LaurentPolynomial.C ((((Q ^ a) i l).coeff (s : ℤ)) *
                (a.factorial : ℂ)⁻¹ *
                (((-Q) ^ b) l j).coeff ((N - s : ℕ) : ℤ) * (b.factorial : ℂ)⁻¹) *
                LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)))
      _ = ∑ l ∈ Finset.univ, ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ *
              (((Q ^ a) i l) * (((-Q) ^ b) l j)).coeff (N : ℤ)) *
              LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a ha =>
            Finset.sum_congr rfl fun b hb => ?_
          have hamem := Finset.mem_range.mp ha
          have hbmem := Finset.mem_range.mp hb
          rw [← Finset.sum_mul, ← map_sum]
          congr 1
          congr 1
          exact hrecon N i j l a b (by omega)
      _ = ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
              LaurentPolynomial.C (((Q ^ a * (-Q) ^ b) i j).coeff (N : ℤ)) *
              LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (N + 1))]
          rw [Finset.sum_congr rfl
            (fun y _ => Finset.sum_comm (s := Finset.univ) (t := Finset.range (N - y + 1)))]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hfac : ∀ l, LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ *
                (((Q ^ a) i l) * (((-Q) ^ b) l j)).coeff (N : ℤ)) *
                  LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ)) =
                (LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
                  LaurentPolynomial.T (-(a : ℤ) + -(b : ℤ))) *
                LaurentPolynomial.C ((((Q ^ a) i l) * (((-Q) ^ b) l j)).coeff (N : ℤ)) := by
            intro l
            rw [map_mul]
            ring
          rw [Finset.sum_congr rfl (fun l _ => hfac l), ← Finset.mul_sum,
            ← map_sum (LaurentPolynomial.C)
              (fun l => (((Q ^ a) i l) * (((-Q) ^ b) l j)).coeff (N : ℤ)) Finset.univ,
            ← HahnSeries.coeff_sum (N : ℤ)
              (x := fun l => ((Q ^ a) i l) * (((-Q) ^ b) l j)),
            ← Matrix.mul_apply]
          ring
      _ = ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ *
              ((-1 : ℂ) ^ b * ((Q ^ (a + b)) i j).coeff (N : ℤ))) *
              LaurentPolynomial.T (-((a + b : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hmat : Q ^ a * ((-1 : ℂ) ^ b • Q ^ b) = (-1 : ℂ) ^ b • (Q ^ a * Q ^ b) := by
            apply Matrix.ext; intro i' j'
            rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.smul_apply, mul_smul_comm]
          have hpow : (Q ^ a * (-Q) ^ b) i j = ((-1 : ℂ) ^ b) • (Q ^ (a + b)) i j := by
            rw [neg_matrix_pow, pow_add, hmat, Matrix.smul_apply]
          rw [hpow, HahnSeries.coeff_smul, smul_eq_mul, hcastT a b,
            ← map_mul (LaurentPolynomial.C)]
      _ = ∑ m ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (m + 1),
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ *
              ((-1 : ℂ) ^ (m - a) * ((Q ^ m) i j).coeff (N : ℤ))) *
              LaurentPolynomial.T (-(m : ℤ)) := by
          refine (sum_range_tri N (fun a b =>
            LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ *
              ((-1 : ℂ) ^ b * ((Q ^ (a + b)) i j).coeff (N : ℤ))) *
              LaurentPolynomial.T (-((a + b : ℕ) : ℤ)))).trans ?_
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a ha => ?_
          have hamem := Finset.mem_range.mp ha
          have hle : a ≤ m := by omega
          show LaurentPolynomial.C ((a.factorial : ℂ)⁻¹ * ((m - a).factorial : ℂ)⁻¹ *
              ((-1 : ℂ) ^ (m - a) * ((Q ^ (a + (m - a))) i j).coeff (N : ℤ))) *
              LaurentPolynomial.T (-((a + (m - a) : ℕ) : ℤ)) = _
          rw [Nat.add_sub_cancel' hle]
      _ = LaurentPolynomial.C (((1 : Matrix J J (LaurentSeries ℂ)) i j).coeff (N : ℤ)) := by
          rw [Finset.sum_congr rfl (fun m _ => hinner m (((Q ^ m) i j).coeff (N : ℤ)))]
          rw [Finset.sum_eq_single 0
            (fun m _ hm => ite_eq_right hm)
            (fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h),
            pow_zero, ite_eq_left rfl]
  rw [hcoeff N]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply, ite_eq_left rfl, ite_eq_left rfl, HahnSeries.coeff_one]
    by_cases hN : N = 0
    · subst hN
      simp
    · rw [ite_eq_right (show ((N : ℤ)) ≠ 0 by exact_mod_cast hN), map_zero,
        PowerSeries.coeff_one N, ite_eq_right hN]
  · rw [Matrix.one_apply, ite_eq_right hij, HahnSeries.coeff_zero, map_zero,
      ite_eq_right hij]
    simp

/-- The monomial embedding of a constant Novikov series distributes over finite sums. -/
private theorem novikovSingle_zero_sum {Q : Type*} [Semiring Q] {J : Type*} [Fintype J]
    {H : Type*} [AddZeroClass H] {N : H →+ ℝ} (c : J → Q) :
    (∑ l : J, TauCeti.NovikovSeries.single (0 : H) (c l) :
        TauCeti.NovikovSeries Q H N) =
      TauCeti.NovikovSeries.single (0 : H) (∑ l : J, c l) := by
  have h : ∀ (s : Finset J),
      (∑ l ∈ s, TauCeti.NovikovSeries.single (0 : H) (c l) :
          TauCeti.NovikovSeries Q H N) =
        TauCeti.NovikovSeries.single (0 : H) (∑ l ∈ s, c l) := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, TauCeti.NovikovSeries.single_zero]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← TauCeti.NovikovSeries.single_add]
  exact h Finset.univ

/-- At the origin of the bulk and curve variables the matrix of the descendant fundamental solution
is `exp (c ∪ / z)`, with `c` the value of the bulk series there: it is invertible and its inverse is
`exp (-c ∪ / z)`. -/
theorem isDescendantMatrixEvaluation_origin
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (hpos : ∀ x : D, x ≠ 0 → 0 < energy x)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (h00 : exponent 0 = 0) (h0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (hdeg : ∀ k, ∃ q, Even q ∧ ∀ a, (((u a).coeff 0).coeff 0).coeff k ≠ 0 → δ a = q)
    (M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy))
    (hM : IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M) :
    let origin (x : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ)))) D energy) :=
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))) ((x.coeff 0).coeff 0)) :
        TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ)))) D energy)
    let cup : Matrix J J (LaurentSeries ℂ) := Matrix.of fun i j =>
      ∑ a, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b j) i)
    IsUnit (M.map origin) ∧ ∀ i j k (z : ℤ),
      ((((Ring.inverse (M.map origin) i j).coeff 0).coeff 0).coeff k).coeff z =
        if z ≤ 0 then
          (((-cup) ^ (-z).toNat) i j).coeff k / (Nat.factorial (-z).toNat : ℂ)
        else 0 := by
  classical
  set origin := (fun x : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
      D energy =>
    (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
        ((x.coeff 0).coeff 0)) :
      TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ)))) D energy))
  have hFd : ∀ (i j : J) (K z : ℤ),
      ((((M i j).coeff 0).coeff 0).coeff K).coeff z =
        if _hK : 0 ≤ K then
          if z ≤ 0 then ((-z).toNat.factorial : ℂ)⁻¹ *
            (((Matrix.of fun i' j' : J => ∑ a : J, ((u a).coeff 0).coeff 0 *
              HahnSeries.C (b.repr (b a * b j') i')) ^ (-z).toNat) i j).coeff K
          else 0
        else 0 :=
    fun i j K z => descendantMatrixEvaluation_coeff_eq_cup_pow Y b degree D
      energy hpos p exponent hexpD h00 h0 character hc u hu δ hdeg hb M hM i j K z
  set cup : Matrix J J (LaurentSeries ℂ) := Matrix.of fun i j =>
    ∑ a, ((u a).coeff 0).coeff 0 * HahnSeries.C (b.repr (b a * b j) i) with hcup
  have hvz : ∀ (a : ℕ) (i j : J) (r : ℤ), r < (a : ℤ) → ((cup ^ a) i j).coeff r = 0 := by
    intro a i j r hr
    have h := cup_pow_coeff_eq_zero_of_lt Y b D energy p u hu i j a r hr
    rwa [← hcup] at h
  have hnegvz : ∀ (a : ℕ) (i j : J) (r : ℤ), r < (a : ℤ) → (((-cup) ^ a) i j).coeff r = 0 :=
    fun a i j r hr => neg_pow_coeff_eq_zero_of_lt cup hvz a i j r hr
  set F : Matrix J J (PowerSeries (LaurentPolynomial ℂ)) := Matrix.of fun i j =>
    PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
      LaurentPolynomial.C ((((cup ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
        LaurentPolynomial.T (-(a : ℤ)) with hF
  set G : Matrix J J (PowerSeries (LaurentPolynomial ℂ)) := Matrix.of fun i j =>
    PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
      LaurentPolynomial.C ((((-cup) ^ a) i j).coeff (n : ℤ) * (a.factorial : ℂ)⁻¹) *
        LaurentPolynomial.T (-(a : ℤ)) with hG
  have hMentry : ∀ (i j : J), ((M i j).coeff 0).coeff 0 =
      HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (F i j) := by
    intro i j
    apply HahnSeries.coeff_injective
    funext K
    apply LaurentPolynomial.ext
    intro z
    have hFentry : F i j = PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
        LaurentPolynomial.C ((((cup ^ a) i j).coeff (n : ℤ)) * (a.factorial : ℂ)⁻¹) *
          LaurentPolynomial.T (-(a : ℤ)) := by
      rw [hF]
      exact Matrix.of_apply _ i j
    rw [hFentry, ofPowerSeries_expMat_coeff cup hvz i j K z]
    exact hFd i j K z
  set emb : Matrix J J (PowerSeries (LaurentPolynomial ℂ)) →
      Matrix J J (TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
        D energy) :=
    fun A => Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
          (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (A i j)))
  have hFG : F * G = 1 := by
    rw [hF, hG]
    exact expMat_mul_expMat_neg_eq_one cup hvz
  have hGF : G * F = 1 := by
    rw [hG, hF]
    have h := expMat_mul_expMat_neg_eq_one (-cup) hnegvz
    rwa [neg_neg] at h
  have hMmap : M.map origin = emb F := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply]
    show TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
            (((M i j).coeff 0).coeff 0)) = emb F i j
    rw [hMentry]
    rfl
  have hstep : ∀ (A B : Matrix J J (PowerSeries (LaurentPolynomial ℂ))) (i l j : J),
      emb A i l * emb B l j = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
          (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (A i l * B l j))) := by
    intro A B i l j
    show TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
            (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (A i l))) *
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
            (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (B l j))) = _
    rw [TauCeti.NovikovSeries.single_mul_single, add_zero,
      ← map_mul (TauCeti.SuperMvPowerSeries.C p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))),
      ← map_mul (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ))]
  have hemb_mul : ∀ A B, emb A * emb B = emb (A * B) := by
    intro A B
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    show (∑ l, emb A i l * emb B l j) = emb (A * B) i j
    rw [Finset.sum_congr rfl (fun l _ => hstep A B i l j),
      novikovSingle_zero_sum (fun l =>
        TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
          (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (A i l * B l j))),
      ← map_sum (TauCeti.SuperMvPowerSeries.C p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))),
      ← map_sum (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ)),
      ← Matrix.mul_apply]
    rfl
  have hemb_one : emb 1 = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    show TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
            (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) ((1 : Matrix J J (PowerSeries (LaurentPolynomial ℂ))) i j))) = _
    by_cases hij : i = j
    · rw [ite_eq_left hij, Matrix.one_apply, ite_eq_left hij, map_one, map_one,
        TauCeti.NovikovSeries.single_zero_one]
    · rw [ite_eq_right hij, Matrix.one_apply, ite_eq_right hij, map_zero, map_zero,
        TauCeti.NovikovSeries.single_zero]
  have hMN : M.map origin * emb G = 1 := by
    rw [hMmap, hemb_mul, hFG, hemb_one]
  have hNM : emb G * M.map origin = 1 := by
    rw [hMmap, hemb_mul, hGF, hemb_one]
  have hGentry : ∀ (i j : J), G i j = PowerSeries.mk fun n =>
      ∑ b ∈ Finset.range (n + 1),
        LaurentPolynomial.C ((((-cup) ^ b) i j).coeff (n : ℤ) * (b.factorial : ℂ)⁻¹) *
          LaurentPolynomial.T (-(b : ℤ)) := by
    intro i j
    rw [hG]
    exact Matrix.of_apply _ i j
  let u : (Matrix J J (TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
        D energy))ˣ := ⟨M.map origin, emb G, hMN, hNM⟩
  have hunit : IsUnit (M.map origin) := ⟨u, rfl⟩
  have hInv : Ring.inverse (M.map origin) = emb G := Ring.inverse_unit u
  refine ⟨?_, ?_⟩
  · exact hunit
  · intro i j k z
    rw [hInv]
    show ((((TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
          (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℂ) (G i j)))).coeff 0).coeff 0).coeff k).coeff z = _
    rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
    rw [hGentry, ofPowerSeries_expMat_coeff (-cup) hnegvz i j k z]
    by_cases hz : z ≤ 0
    · have hR : (if z ≤ 0 then
            (((-cup) ^ (-z).toNat) i j).coeff k / (Nat.factorial (-z).toNat : ℂ) else 0) =
          (((-cup) ^ (-z).toNat) i j).coeff k / (Nat.factorial (-z).toNat : ℂ) :=
        ite_eq_left hz
      rw [hR]
      by_cases hk : 0 ≤ k
      · rw [dite_eq_left hk, ite_eq_left hz, div_eq_mul_inv]
        ring
      · rw [dite_eq_right hk]
        have h0 := hnegvz (-z).toNat i j k (by
          have hnat : (0 : ℤ) ≤ ((-z).toNat : ℤ) := Int.natCast_nonneg _
          omega)
        rw [h0, zero_div]
    · have hR : (if z ≤ 0 then
            (((-cup) ^ (-z).toNat) i j).coeff k / (Nat.factorial (-z).toNat : ℂ) else 0) =
          0 := ite_eq_right hz
      rw [hR]
      by_cases hk : 0 ≤ k
      · rw [dite_eq_left hk, ite_eq_right hz]
      · rw [dite_eq_right hk]

end HodgeAtoms
