module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

/-- If two Laurent series over a commutative ring have all coefficients vanishing outside
multiples of `n`, then so does their product. -/
theorem laurentSeries_dvd_coeff_mul {R : Type*} [CommRing R] (n : ℤ)
    {x y : LaurentSeries R}
    (hx : ∀ k : ℤ, ¬ n ∣ k → x.coeff k = 0)
    (hy : ∀ k : ℤ, ¬ n ∣ k → y.coeff k = 0) :
    ∀ k : ℤ, ¬ n ∣ k → (x * y).coeff k = 0 := by
  intro k hk
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd : p.1 + p.2 = k := (Finset.mem_antidiagonal.mp hp).2.2
  by_cases h1 : n ∣ p.1
  · have h2 : ¬ n ∣ p.2 := fun h2 => hk (hadd ▸ dvd_add h1 h2)
    rw [hy p.2 h2, mul_zero]
  · rw [hx p.1 h1, zero_mul]

/-- The Laurent series over a commutative ring whose coefficients vanish outside multiples
of `n` form a subring of `LaurentSeries R`. -/
theorem laurentSeries_dvd_subring_exists {R : Type*} [CommRing R] (n : ℤ) :
    ∃ S : Subring (LaurentSeries R),
      ∀ x : LaurentSeries R, x ∈ S ↔ ∀ k : ℤ, ¬ n ∣ k → x.coeff k = 0 := by
  refine ⟨{
    carrier := {x : LaurentSeries R | ∀ k : ℤ, ¬ n ∣ k → x.coeff k = 0}
    mul_mem' := fun hx hy => laurentSeries_dvd_coeff_mul n hx hy
    one_mem' := fun k hk => by
      rw [HahnSeries.coeff_one, ite_eq_right (fun h0 : k = 0 => hk (h0 ▸ dvd_zero n))]
    add_mem' := fun hx hy k hk => by
      rw [HahnSeries.coeff_add, hx k hk, hy k hk, add_zero]
    zero_mem' := fun k _ => HahnSeries.coeff_zero
    neg_mem' := fun hx k hk => by
      rw [HahnSeries.coeff_neg, hx k hk, neg_zero] }, fun _ => Iff.rfl⟩

/-- If a triangular family `T` of Novikov super series has all coefficients in a subring `S`,
and substituting `T` into `f` yields a series `out` with all coefficients in `S`, then `f`
itself has all coefficients in `S`. -/
theorem novikovSuperSubstitution_subring_of_out {L D K : Type} [CommRing L]
    [AddCommMonoid D] [LinearOrder K] [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (S : Subring L) {T : K → 𝓡[par, energy, L, D]}
    (hT0 : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (hTS : ∀ a d m, ((T a).coeff d).coeff m ∈ S)
    {f out : 𝓡[par, energy, L, D]}
    (hout : ∀ d m, (out.coeff d).coeff m ∈ S)
    (h : NovikovSuperSubstitution par energy T f out) :
    ∀ d m, (f.coeff d).coeff m ∈ S := fun d m =>
  novikovSuperSubstitution_homogeneous_of_out (Γ := ℤ) (G := fun _ => S.toAddSubgroup)
    hpos hfin (fun _ _ _ _ ha hb => S.mul_mem ha hb) 0 S.one_mem hT0 hT1 hTS (δ := 0) hout h d m

/-- If a family `V` of Novikov super series with vanishing constant term at zero has all
coefficients in a subring `S`, and `f` has all coefficients in `S`, then any substitution
`out` of `V` into `f` has all coefficients in `S`. -/
theorem novikovSuperSubstitution_subring {L D K : Type} [CommRing L]
    [AddCommMonoid D] [LinearOrder K] [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (S : Subring L) {V : K → 𝓡[par, energy, L, D]}
    (hV0 : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (hVS : ∀ a d m, ((V a).coeff d).coeff m ∈ S)
    {f out : 𝓡[par, energy, L, D]}
    (hf : ∀ d m, (f.coeff d).coeff m ∈ S)
    (h : NovikovSuperSubstitution par energy V f out) :
    ∀ d m, (out.coeff d).coeff m ∈ S := fun d m =>
  novikovSuperSubstitution_homogeneous (Γ := ℤ) (G := fun _ => S.toAddSubgroup)
    hpos hfin (fun _ _ _ _ ha hb => S.mul_mem ha hb) 0 S.one_mem hV0 hVS (δ := 0) hf h d m

/-- If a triangular family `T` of Novikov super series over `LaurentSeries R` has all Laurent
coefficients vanishing outside multiples of `n`, then any family `V` satisfying `V_a(T) = X_a`
also has all Laurent coefficients vanishing outside multiples of `n`. -/
theorem novikovSuperSubstitution_laurent_stride_inverse {R D K : Type} [CommRing R]
    [AddCommMonoid D] [LinearOrder K] [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (n : ℤ) {T V : K → 𝓡[par, energy, LaurentSeries R, D]}
    (hT0 : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (hTn : ∀ a d m k, ¬ n ∣ k → (((T a).coeff d).coeff m).coeff k = 0)
    (hTV : ∀ a, NovikovSuperSubstitution par energy T (V a)
      (NovikovSeries.single 0 (SuperMvPowerSeries.X par
        (AlgHom.id (LaurentSeries R) (LaurentSeries R)) a))) :
    ∀ a d m k, ¬ n ∣ k → (((V a).coeff d).coeff m).coeff k = 0 := by
  obtain ⟨S, hS⟩ := laurentSeries_dvd_subring_exists (R := R) n
  intro a d m
  refine (hS _).mp (novikovSuperSubstitution_subring_of_out hpos hfin S hT0 hT1
    (fun b d' m' => (hS _).mpr (hTn b d' m')) (fun d' m' => ?_) (hTV a) d m)
  rw [SuperMvPowerSeries.X_def]
  exact novikovSuper_homogeneous_single (Γ := ℤ) (G := fun _ => S.toAddSubgroup)
    (par := par) (energy := energy) 0 S.one_mem 0 (Finsupp.single a 1) d' m'

/-- If a family `V` of Novikov super series over `LaurentSeries R` with vanishing constant
term at zero has all Laurent coefficients vanishing outside multiples of `n`, and `f` does
too, then any substitution `out` of `V` into `f` has all Laurent coefficients vanishing
outside multiples of `n`. -/
theorem novikovSuperSubstitution_laurent_stride {R D K : Type} [CommRing R]
    [AddCommMonoid D] [LinearOrder K] [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (n : ℤ) {V : K → 𝓡[par, energy, LaurentSeries R, D]}
    (hV0 : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (hVn : ∀ a d m k, ¬ n ∣ k → (((V a).coeff d).coeff m).coeff k = 0)
    {f out : 𝓡[par, energy, LaurentSeries R, D]}
    (hfn : ∀ d m k, ¬ n ∣ k → ((f.coeff d).coeff m).coeff k = 0)
    (h : NovikovSuperSubstitution par energy V f out) :
    ∀ d m k, ¬ n ∣ k → ((out.coeff d).coeff m).coeff k = 0 := by
  obtain ⟨S, hS⟩ := laurentSeries_dvd_subring_exists (R := R) n
  intro d m
  exact (hS _).mp (novikovSuperSubstitution_subring hpos hfin S hV0
    (fun a d' m' => (hS _).mpr (hVn a d' m')) (fun d' m' => (hS _).mpr (hfn d' m')) h d m)

end HodgeAtoms
