module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_extension
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_moments
public import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_constants.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open PowerSeries

namespace HodgeAtoms

section SShift

variable {N J : Type*} [AddCommGroup N] [LinearOrder J]

/-- A power series in `s` with a fixed `ℤ`-shift `m`, embedded in the twist series ring on
`heatCone D s ε`. -/
def sShiftSeries (θ : J → ℤ) (D : AddSubmonoid N) (s ε : J)
    (hA : ∀ x ∈ heatCone D s ε, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (m : ℤ) (P : PowerSeries ℂ) : TwistSeries (familyTwist θ (heatCone D s ε) hA) :=
  TwistSeries.ofFun (familyTwist θ (heatCone D s ε) hA) fun g =>
    if g.1 = (0, m) ∧ g.2 = Finsupp.single s (g.2 s) then PowerSeries.coeff (g.2 s) P else 0

theorem sShiftSeries_coeff (θ : J → ℤ) (D : AddSubmonoid N) (s ε : J) (hsε : s ≠ ε)
    (hs : ¬ Odd (θ s))
    (hA : ∀ x ∈ heatCone D s ε, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (m : ℤ) (P : PowerSeries ℂ)
    (hP : ∀ a : ℕ, 3 * m + (a : ℤ) < 0 → PowerSeries.coeff a P = 0)
    (g : (N × ℤ) × (J →₀ ℕ)) :
    (sShiftSeries θ D s ε hA m P).coeff g =
      if g.1 = (0, m) ∧ g.2 = Finsupp.single s (g.2 s) then PowerSeries.coeff (g.2 s) P else 0 := by
  rw [sShiftSeries, TwistSeries.ofFun_coeff]
  by_cases hg : g.1 = (0, m) ∧ g.2 = Finsupp.single s (g.2 s)
  · rw [ite_eq_left hg]
    by_cases hK : g ∈ (familyTwist θ (heatCone D s ε) hA).K ∧
        (familyTwist θ (heatCone D s ε) hA).good g
    · exact ite_eq_left hK
    · rw [ite_eq_right hK]
      symm
      apply hP (g.2 s)
      by_contra hge
      apply hK
      refine ⟨?_, ?_⟩
      · rw [familyTwist_mem_K, mem_heatCone]
        have h1 : g.1.1 = 0 := congrArg Prod.fst hg.1
        have h2 : g.1.2 = m := congrArg Prod.snd hg.1
        have hε0 : g.2 ε = 0 := by
          rw [hg.2, Finsupp.single_eq_of_ne hsε.symm]
        rw [h1, h2, hε0]
        exact ⟨D.zero_mem, by omega⟩
      · rw [familyTwist_good]
        intro j hj
        have hjs : j ≠ s := fun h => hs (h ▸ hj)
        rw [hg.2, Finsupp.single_eq_of_ne hjs]
        exact Nat.zero_le _
  · rw [ite_eq_right hg, ite_self]

theorem sShiftSeries_one (θ : J → ℤ) (D : AddSubmonoid N) (s ε : J) (hsε : s ≠ ε)
    (hs : ¬ Odd (θ s))
    (hA : ∀ x ∈ heatCone D s ε, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite) :
    sShiftSeries θ D s ε hA 0 1 = 1 := by
  refine TwistSeries.ext_of_mem fun g _ _ => ?_
  rw [sShiftSeries_coeff θ D s ε hsε hs hA 0 1 (fun a ha => by omega), TwistSeries.coeff_one]
  by_cases hg0 : g = 0
  · subst hg0
    rw [ite_eq_left ⟨rfl, by simp⟩, ite_eq_left rfl]
    show PowerSeries.coeff 0 1 = 1
    simp
  · rw [ite_eq_right hg0]
    by_cases hg : g.1 = (0, 0) ∧ g.2 = Finsupp.single s (g.2 s)
    · rw [ite_eq_left hg, PowerSeries.coeff_one]
      have hne : g.2 s ≠ 0 := by
        intro h0
        apply hg0
        refine Prod.ext hg.1 ?_
        rw [hg.2, h0, Finsupp.single_zero]
        rfl
      exact ite_eq_right hne
    · exact ite_eq_right hg

theorem sShiftSeries_mul (θ : J → ℤ) (D : AddSubmonoid N) (s ε : J) (hsε : s ≠ ε)
    (hs : ¬ Odd (θ s))
    (hA : ∀ x ∈ heatCone D s ε, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (m₁ m₂ : ℤ) (P Q : PowerSeries ℂ)
    (hP : ∀ a : ℕ, 3 * m₁ + (a : ℤ) < 0 → PowerSeries.coeff a P = 0)
    (hQ : ∀ a : ℕ, 3 * m₂ + (a : ℤ) < 0 → PowerSeries.coeff a Q = 0) :
    sShiftSeries θ D s ε hA m₁ P * sShiftSeries θ D s ε hA m₂ Q =
      sShiftSeries θ D s ε hA (m₁ + m₂) (P * Q) := by
  have hPQ : ∀ a : ℕ, 3 * (m₁ + m₂) + (a : ℤ) < 0 → PowerSeries.coeff a (P * Q) = 0 := by
    intro a ha
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h1 : 3 * m₁ + (ab.1 : ℤ) < 0
    · rw [hP ab.1 h1, zero_mul]
    · rw [hQ ab.2 (by omega), mul_zero]
  refine TwistSeries.ext_of_mem fun g hK hgood => ?_
  rw [TwistSeries.coeff_mul _ _ ⟨hK, hgood⟩, sShiftSeries_coeff θ D s ε hsε hs hA (m₁ + m₂) (P * Q) hPQ]
  by_cases hg : g.1 = (0, m₁ + m₂) ∧ g.2 = Finsupp.single s (g.2 s)
  · rw [ite_eq_left hg, PowerSeries.coeff_mul]
    let emb : ℕ × ℕ → ((N × ℤ) × (J →₀ ℕ)) × ((N × ℤ) × (J →₀ ℕ)) :=
      fun ab => (((0, m₁), Finsupp.single s ab.1), ((0, m₂), Finsupp.single s ab.2))
    have hinj : Function.Injective emb := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : Finsupp.single s a₁ = Finsupp.single s a₂ := congrArg (fun x => x.1.2) h
      have h2 : Finsupp.single s b₁ = Finsupp.single s b₂ := congrArg (fun x => x.2.2) h
      have ha : a₁ = a₂ := by simpa using DFunLike.congr_fun h1 s
      have hb : b₁ = b₂ := by simpa using DFunLike.congr_fun h2 s
      exact Prod.ext ha hb
    have hmem_of_ne : ∀ p ∈ (familyTwist θ (heatCone D s ε) hA).anti g,
        (familyTwist θ (heatCone D s ε) hA).sgn p.1 p.2 *
          (sShiftSeries θ D s ε hA m₁ P).coeff p.1 *
          (sShiftSeries θ D s ε hA m₂ Q).coeff p.2 ≠ 0 →
        p ∈ (Finset.HasAntidiagonal.antidiagonal (g.2 s)).image emb := by
      intro p hp hne
      obtain ⟨-, -, hsum⟩ := ((familyTwist θ (heatCone D s ε) hA).mem_anti g p).mp hp
      have h1 : p.1.1 = (0, m₁) ∧ p.1.2 = Finsupp.single s (p.1.2 s) := by
        by_contra h
        apply hne
        rw [sShiftSeries_coeff θ D s ε hsε hs hA m₁ P hP, ite_eq_right h, mul_zero, zero_mul]
      have h2 : p.2.1 = (0, m₂) ∧ p.2.2 = Finsupp.single s (p.2.2 s) := by
        by_contra h
        apply hne
        rw [sShiftSeries_coeff θ D s ε hsε hs hA m₂ Q hQ, ite_eq_right h, mul_zero]
      refine Finset.mem_image.mpr ⟨(p.1.2 s, p.2.2 s), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
      · have hs_eq := congrArg (fun x : (N × ℤ) × (J →₀ ℕ) => x.2 s) hsum
        exact hs_eq
      · exact Prod.ext (Prod.ext h1.1.symm h1.2.symm) (Prod.ext h2.1.symm h2.2.symm)
    have hterm_emb : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal (g.2 s),
        (if emb ab ∈ (familyTwist θ (heatCone D s ε) hA).anti g then
          (familyTwist θ (heatCone D s ε) hA).sgn (emb ab).1 (emb ab).2 *
            (sShiftSeries θ D s ε hA m₁ P).coeff (emb ab).1 *
            (sShiftSeries θ D s ε hA m₂ Q).coeff (emb ab).2 else 0) =
        PowerSeries.coeff ab.1 P * PowerSeries.coeff ab.2 Q := by
      intro ab hab
      have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hsgn1 : (familyTwist θ (heatCone D s ε) hA).sgn (emb ab).1 (emb ab).2 = 1 := by
        rw [familyTwist_sgn, bulkCrossExp_def]
        have hz : (Finsupp.single s ab.1 : J →₀ ℕ).sum (fun j n => n *
            (Finsupp.single s ab.2 : J →₀ ℕ).sum (fun k nk =>
              if Odd (θ j) ∧ Odd (θ k) ∧ k < j then nk else 0)) = 0 := by
          simp only [Finsupp.sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjs : j = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
          rw [hjs]
          have hz2 : (∑ x ∈ (Finsupp.single s ab.2).support,
              if Odd (θ s) ∧ Odd (θ x) ∧ x < s then (Finsupp.single s ab.2) x else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hs h.1
          rw [hz2, mul_zero]
        rw [hz, pow_zero]
      by_cases hmem : emb ab ∈ (familyTwist θ (heatCone D s ε) hA).anti g
      · rw [ite_eq_left hmem, hsgn1, one_mul,
          sShiftSeries_coeff θ D s ε hsε hs hA m₁ P hP,
          sShiftSeries_coeff θ D s ε hsε hs hA m₂ Q hQ]
        dsimp only [emb]
        simp only [Finsupp.single_eq_same, and_self, ↓reduceIte]
      · rw [ite_eq_right hmem]
        symm
        by_cases h1 : 3 * m₁ + (ab.1 : ℤ) < 0
        · rw [hP ab.1 h1, zero_mul]
        · by_cases h2 : 3 * m₂ + (ab.2 : ℤ) < 0
          · rw [hQ ab.2 h2, mul_zero]
          · exfalso
            apply hmem
            refine ((familyTwist θ (heatCone D s ε) hA).mem_anti g (emb ab)).mpr ⟨?_, ?_, ?_⟩
            · rw [familyTwist_mem_K, mem_heatCone]
              refine ⟨D.zero_mem, ?_⟩
              dsimp only [emb]
              simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hsε.symm]
              omega
            · rw [familyTwist_mem_K, mem_heatCone]
              refine ⟨D.zero_mem, ?_⟩
              dsimp only [emb]
              simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hsε.symm]
              omega
            · refine Prod.ext ?_ ?_
              · rw [hg.1]
                exact Prod.ext (add_zero _) rfl
              · rw [hg.2, ← hsum_ab, Finsupp.single_add]
                rfl
    have hsum_eq :
        ∑ p ∈ (familyTwist θ (heatCone D s ε) hA).anti g,
          (familyTwist θ (heatCone D s ε) hA).sgn p.1 p.2 *
            (sShiftSeries θ D s ε hA m₁ P).coeff p.1 *
            (sShiftSeries θ D s ε hA m₂ Q).coeff p.2 =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (g.2 s)).image emb,
          if p ∈ (familyTwist θ (heatCone D s ε) hA).anti g then
            (familyTwist θ (heatCone D s ε) hA).sgn p.1 p.2 *
              (sShiftSeries θ D s ε hA m₁ P).coeff p.1 *
              (sShiftSeries θ D s ε hA m₂ Q).coeff p.2 else 0 := by
      symm
      rw [Finset.sum_ite_mem]
      refine Finset.sum_subset Finset.inter_subset_right ?_
      intro p hp hnot
      by_contra hne
      exact hnot (Finset.mem_inter.mpr ⟨hmem_of_ne p hp hne, hp⟩)
    rw [hsum_eq, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_congr rfl hterm_emb
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨-, -, hsum⟩ := ((familyTwist θ (heatCone D s ε) hA).mem_anti g p).mp hp
    by_cases h1 : p.1.1 = (0, m₁) ∧ p.1.2 = Finsupp.single s (p.1.2 s)
    · by_cases h2 : p.2.1 = (0, m₂) ∧ p.2.2 = Finsupp.single s (p.2.2 s)
      · exfalso
        apply hg
        refine ⟨?_, ?_⟩
        · rw [← hsum, Prod.fst_add, h1.1, h2.1]
          exact Prod.ext (add_zero _) rfl
        · have hs_eq : g.2 = Finsupp.single s (p.1.2 s + p.2.2 s) := by
            rw [← hsum, Prod.snd_add, h1.2, h2.2, Finsupp.single_add]
            simp
          rw [hs_eq, Finsupp.single_eq_same]
      · rw [sShiftSeries_coeff θ D s ε hsε hs hA m₂ Q hQ, ite_eq_right h2, mul_zero]
    · rw [sShiftSeries_coeff θ D s ε hsε hs hA m₁ P hP, ite_eq_right h1, mul_zero, zero_mul]

theorem sShiftSeries_pow (θ : J → ℤ) (D : AddSubmonoid N) (s ε : J) (hsε : s ≠ ε)
    (hs : ¬ Odd (θ s))
    (hA : ∀ x ∈ heatCone D s ε, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (m : ℤ) (P : PowerSeries ℂ)
    (hP : ∀ a : ℕ, 3 * m + (a : ℤ) < 0 → PowerSeries.coeff a P = 0) (k : ℕ) :
    (sShiftSeries θ D s ε hA m P) ^ k = sShiftSeries θ D s ε hA ((k : ℤ) * m) (P ^ k) := by
  have hPk : ∀ n : ℕ, ∀ a : ℕ, 3 * ((n : ℤ) * m) + (a : ℤ) < 0 →
      PowerSeries.coeff a (P ^ n) = 0 := by
    intro n
    induction n with
    | zero => intro a ha; omega
    | succ n ih =>
      intro a ha
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hmul : 3 * (((n + 1 : ℕ) : ℤ) * m) = 3 * ((n : ℤ) * m) + 3 * m := by
        push_cast; ring
      by_cases h1 : 3 * ((n : ℤ) * m) + (ab.1 : ℤ) < 0
      · rw [ih ab.1 h1, zero_mul]
      · rw [hP ab.2 (by omega), mul_zero]
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact (sShiftSeries_one θ D s ε hsε hs hA).symm
  | succ k ih =>
    rw [pow_succ, ih, sShiftSeries_mul θ D s ε hsε hs hA _ _ _ _ (hPk k) hP, pow_succ]
    congr 1
    push_cast
    ring

end SShift

section MomentMatch

/-- The `j`-th power of `stationaryPhase R` has zero coefficients below `3 * j`. -/
theorem stationaryPhase_pow_coeff_eq_zero_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    (j a : ℕ) (ha : a < 3 * j) :
    PowerSeries.coeff a (stationaryPhase R ^ j) = 0 := by
  induction j generalizing a with
  | zero => omega
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < 3 * j
    · rw [ih ab.1 h1, zero_mul]
    · rw [stationaryPhase_coeff, ite_eq_left (by omega), mul_zero]

/-- Mapping `stationaryPhase ℂ` along `algebraMap ℂ R` recovers `stationaryPhase R`. -/
theorem stationaryPhase_map_complex {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] :
    PowerSeries.map (algebraMap ℂ R) (stationaryPhase ℂ) = stationaryPhase R := by
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_map, stationaryPhase_coeff, stationaryPhase_coeff]
  by_cases hk : k < 3
  · rw [ite_eq_left hk, ite_eq_left hk, map_zero]
  · rw [ite_eq_right hk, ite_eq_right hk, ← IsScalarTower.algebraMap_apply]

/-- Mapping `rescale c (exp ℂ)` along `algebraMap ℂ R` recovers `rescale (algebraMap ℂ R c) (exp R)`. -/
theorem rescale_exp_map_complex {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] (c : ℂ) :
    PowerSeries.map (algebraMap ℂ R) (PowerSeries.rescale c (PowerSeries.exp ℂ)) =
      PowerSeries.rescale (algebraMap ℂ R c) (PowerSeries.exp R) := by
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply]

/-- The finite Gaussian moment identity relating the specialized heat-flow sum to
`centerGaussianMoment`. -/
theorem centerGaussianMoment_heat_sum_eq
    {H : Type} [Ring H] [Algebra ℂ H]
    (ρ_C : H) (hρ_comm : ∀ x : H, Commute x ρ_C)
    (r : ℕ) (hr : 2 ≤ r) (ω : ℂ) (hω : ω ≠ 0)
    (N_op : H →ₗ[ℂ] H) (ηr_coeff : ℂ)
    (hN_pow : ∀ (i : ℕ) (x : H), (ηr_coeff ^ i) • ((N_op ^ i) x) = ((-1 : ℂ) ^ i) • (ρ_C ^ i * x))
    (o : ℤ) (n : ℕ) (y : ℤ → LaurentPolynomial H) (p : ℤ) (M : ℕ) (hM : 6 * n + 1 ≤ M) :
    let A := LaurentPolynomial H
    let R : Type := ↥(Subalgebra.center ℂ A)
    letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
    let u : Aˣ := LaurentPolynomial.genericUnit H
    let z : Rˣ :=
      ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
          rw [LaurentPolynomial.genericUnit_val]
          exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
       ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
          rw [LaurentPolynomial.genericUnit_inv]
          exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
       Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
    let ρ : R := ⟨LaurentPolynomial.C ρ_C, laurentPolynomial_C_mem_center ρ_C hρ_comm⟩
    let scale : ℂ := (1 - (r : ℂ)) * ω
    let c_γ : ℂ := 1 - ((r + 1 : ℕ) : ℂ) / 2
    (∑ b ∈ Finset.range (3 * n + 1),
      (((2 * scale)⁻¹) ^ b * heatCoeff 0 b) •
      ∑ j ∈ Finset.range M, (j.factorial : ℂ)⁻¹ •
      ∑ i ∈ Finset.range M, (i.factorial : ℂ)⁻¹ •
      (N_op ^ i) (
        if 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ) then
          let L : ℤ := (n : ℤ) - (b : ℤ) + (j : ℤ)
          let k : ℤ := o + L
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
            PowerSeries.coeff ab.2
              (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
               (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
               (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
            ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
          (ω ^ (-k) • (y L).coeff (p - (b : ℤ) + (j : ℤ) + (i : ℤ)))
        else 0)) =
    (scale ^ (-(o + (n : ℤ))) •
      ∑ j ∈ Finset.range (2 * n + 1), ∑ l ∈ Finset.range (n + 1),
        let b := n + j - l
        let k := o + (l : ℤ)
        let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
        let a := algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
          (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
          (-(↑(z⁻¹ : Rˣ) : R)) ^ j * (z : R) ^ b *
          PowerSeries.coeff (2 * b) (stationaryPhase R ^ j * PowerSeries.rescale t (PowerSeries.exp R))
        (a : A) * y l).coeff p := by
  intro A R u z ρ scale c_γ
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have : IsScalarTower ℚ ℂ R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hq1 : (1 - (r : ℂ)) ≠ 0 := by
    intro h
    have hr1 : (r : ℂ) = 1 := by linear_combination -h
    have hr1' : r = 1 := by exact_mod_cast hr1
    omega
  have hscale : scale ≠ 0 := mul_ne_zero hq1 hω
  have hC_coeff : ∀ (x : H) (d : ℤ), (LaurentPolynomial.C x).coeff d = if d = 0 then x else 0 := by
    intro x d
    have h1 := LaurentPolynomial.coeff_C_mul_T x 0 d
    rw [LaurentPolynomial.T_zero, mul_one] at h1
    simp [eq_comm, h1]
  have halg_val : ∀ c : ℂ, ((algebraMap ℂ R c : R) : A) = LaurentPolynomial.C (c • (1 : H)) := by
    intro c
    change algebraMap ℂ A c = LaurentPolynomial.C (c • (1 : H))
    rw [Algebra.algebraMap_eq_smul_one]
    exact LaurentPolynomial.ext fun d => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hC_coeff,
        show (1 : A) = LaurentPolynomial.C (1 : H) from (map_one LaurentPolynomial.C).symm, hC_coeff]
      split_ifs <;> simp
  have halg_q : ∀ q : ℚ, ((algebraMap ℚ R q : R) : A) =
      LaurentPolynomial.C ((q : ℂ) • (1 : H)) := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ R, halg_val]
    rfl
  have hz_val : ((z : R) : A) = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val H
  have hzi_val : ((↑(z⁻¹ : Rˣ) : R) : A) = LaurentPolynomial.T (-1) :=
    LaurentPolynomial.genericUnit_inv H
  have hT_pow : ∀ (m : ℤ) (k : ℕ), (LaurentPolynomial.T m : A) ^ k = LaurentPolynomial.T (k * m) := by
    intro m k
    induction k with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ k ih =>
      rw [pow_succ, ih, ← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
  have hcoeff_finset_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → LaurentPolynomial H) (d : ℤ),
      (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
    intro ι s f d
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      rfl
  have hC_smul : ∀ (c : ℂ) (x : H), c • LaurentPolynomial.C x = LaurentPolynomial.C (c • x) := by
    intro c x
    exact LaurentPolynomial.ext fun d => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hC_coeff, hC_coeff]
      split_ifs <;> simp
  have hT_mul_coeff : ∀ (m : ℤ) (f : A) (d : ℤ),
      (LaurentPolynomial.T m * f).coeff d = f.coeff (d - m) := by
    intro m f d
    rw [(LaurentPolynomial.commute_T m f).eq, LaurentPolynomial.coeff_mul_T]
  -- Evaluate the inner `(b, j)` term on the LHS and match it with the `(b, j)` summand of the RHS.
  let term : ℕ → ℕ → ℕ → H := fun b j l =>
    let k : ℤ := o + (l : ℤ)
    let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
    let a := algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
      (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
      (-(↑(z⁻¹ : Rˣ) : R)) ^ j * (z : R) ^ b *
      PowerSeries.coeff (2 * b) (stationaryPhase R ^ j * PowerSeries.rescale t (PowerSeries.exp R))
    scale ^ (-(o + (n : ℤ))) • (((a : A) * y l).coeff p)
  have hterm_zero_of_lt : ∀ b j l, 2 * b < 3 * j → term b j l = 0 := by
    intro b j l hlt
    dsimp only [term]
    have hcoeff0 : PowerSeries.coeff (2 * b) (stationaryPhase R ^ j *
        PowerSeries.rescale (algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - ((o + (l : ℤ) : ℤ) : ℚ)) -
          ρ * ↑(z⁻¹ : Rˣ)) (PowerSeries.exp R)) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [stationaryPhase_pow_coeff_eq_zero_of_lt j ab.1 (by omega), zero_mul]
    rw [hcoeff0, mul_zero]
    simp
  have hstep_bj : ∀ b ∈ Finset.range (3 * n + 1), ∀ j ∈ Finset.range M,
      (((2 * scale)⁻¹) ^ b * heatCoeff 0 b) •
        ((j.factorial : ℂ)⁻¹ •
          ∑ i ∈ Finset.range M, (i.factorial : ℂ)⁻¹ •
            (N_op ^ i) (
              if 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ) then
                let L : ℤ := (n : ℤ) - (b : ℤ) + (j : ℤ)
                let k : ℤ := o + L
                (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
                  PowerSeries.coeff ab.2
                    (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
                     (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
                     (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
                  ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
                (ω ^ (-k) • (y L).coeff (p - (b : ℤ) + (j : ℤ) + (i : ℤ)))
              else 0)) =
      if 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ) then term b j ((n : ℤ) - (b : ℤ) + (j : ℤ)).toNat else 0 := by
    intro b hb j _
    have hb_le : b ≤ 3 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    by_cases hL : 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ)
    swap
    · simp only [ite_eq_right hL, map_zero, smul_zero, Finset.sum_const_zero]
    simp only [ite_eq_left hL]
    set l : ℕ := ((n : ℤ) - (b : ℤ) + (j : ℤ)).toNat with hl_def
    have hl_cast : (l : ℤ) = (n : ℤ) - (b : ℤ) + (j : ℤ) := Int.toNat_of_nonneg hL
    set k : ℤ := o + (l : ℤ) with hk_def
    have hk_eq : o + ((n : ℤ) - (b : ℤ) + (j : ℤ)) = k := by rw [← hl_cast]
    -- Rewrite the inner `ab` convolution as a single PowerSeries coefficient.
    have hconv : ∀ i : ℕ,
        (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
          PowerSeries.coeff ab.2
            (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
             (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
             (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
          ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) =
        (-scale) ^ j * ηr_coeff ^ i *
          PowerSeries.coeff (2 * b)
            (PowerSeries.X ^ i * (stationaryPhase ℂ ^ j *
              PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ))) := by
      intro i
      have h1 : ∀ ab : ℕ × ℕ,
          PowerSeries.coeff ab.2
            (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
             (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
             (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
          ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) =
          PowerSeries.coeff ab.1 (PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ)) *
          PowerSeries.coeff ab.2
            (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
             (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
             (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) := by
        intro ab
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast, one_div]
        push_cast
        ring
      simp_rw [h1]
      rw [← PowerSeries.coeff_mul]
      have hps : PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) *
          (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
           (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
           (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) =
          PowerSeries.C ((-scale) ^ j * ηr_coeff ^ i) *
            (PowerSeries.X ^ i * (stationaryPhase ℂ ^ j *
              PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ))) := by
        rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
        have hexp : PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) *
            PowerSeries.rescale c_γ (PowerSeries.exp ℂ) =
            PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ) := by
          rw [PowerSeries.exp_mul_exp_eq_exp_add, show -(k : ℂ) + c_γ = c_γ - (k : ℂ) by ring]
        calc
          PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) *
              (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
               (PowerSeries.C ((-scale) ^ j) * stationaryPhase ℂ ^ j) *
               (PowerSeries.C (ηr_coeff ^ i) * PowerSeries.X ^ i))
              = (PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) *
                  PowerSeries.rescale c_γ (PowerSeries.exp ℂ)) *
                (PowerSeries.C ((-scale) ^ j) * PowerSeries.C (ηr_coeff ^ i)) *
                (PowerSeries.X ^ i * stationaryPhase ℂ ^ j) := by ring
          _ = PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ) *
                PowerSeries.C ((-scale) ^ j * ηr_coeff ^ i) *
                (PowerSeries.X ^ i * stationaryPhase ℂ ^ j) := by rw [hexp, ← map_mul]
          _ = PowerSeries.C ((-scale) ^ j * ηr_coeff ^ i) *
                (PowerSeries.X ^ i * (stationaryPhase ℂ ^ j *
                  PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ))) := by ring
      rw [hps, PowerSeries.coeff_C_mul]
    -- Simplify the `i` sum using `hN_pow` and `coeff_X_pow_mul'`.
    let fℂ : PowerSeries ℂ := stationaryPhase ℂ ^ j *
      PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ)
    have hsum_i :
        (∑ i ∈ Finset.range M, (i.factorial : ℂ)⁻¹ •
          (N_op ^ i) (
            (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
              PowerSeries.coeff ab.2
                (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
                 (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
                 (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
              ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
            (ω ^ (-k) • (y l).coeff (p - (b : ℤ) + (j : ℤ) + (i : ℤ))))) =
        ((-scale) ^ j * ω ^ (-k)) •
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
            ((ab.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ ab.2 * PowerSeries.coeff ab.1 fℂ) •
              (ρ_C ^ ab.2 * (y l).coeff (p - (b : ℤ) + (j : ℤ) + (ab.2 : ℤ))) := by
      have hterm_i : ∀ i : ℕ,
          (i.factorial : ℂ)⁻¹ •
            (N_op ^ i) (
              (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
                PowerSeries.coeff ab.2
                  (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
                   (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
                   (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
                ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
              (ω ^ (-k) • (y l).coeff (p - (b : ℤ) + (j : ℤ) + (i : ℤ)))) =
          ((-scale) ^ j * ω ^ (-k)) •
            (((i.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ i *
              PowerSeries.coeff (2 * b) (PowerSeries.X ^ i * fℂ)) •
                (ρ_C ^ i * (y l).coeff (p - (b : ℤ) + (j : ℤ) + (i : ℤ)))) := by
        intro i
        rw [hconv i, smul_smul, map_smul, smul_smul,
          show (i.factorial : ℂ)⁻¹ * ((-scale) ^ j * ηr_coeff ^ i *
            PowerSeries.coeff (2 * b) (PowerSeries.X ^ i * fℂ) * ω ^ (-k)) =
            ((-scale) ^ j * ω ^ (-k)) * ((i.factorial : ℂ)⁻¹ *
              PowerSeries.coeff (2 * b) (PowerSeries.X ^ i * fℂ)) * ηr_coeff ^ i by ring,
          mul_smul, hN_pow i, smul_smul, smul_smul]
        congr 1
        ring
      simp_rw [hterm_i, ← Finset.smul_sum]
      congr 1
      have h2b_lt : 2 * b + 1 ≤ M := by omega
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr h2b_lt)]
      · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x z =>
          ((z.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ z * PowerSeries.coeff x fℂ) •
            (ρ_C ^ z * (y l).coeff (p - (b : ℤ) + (j : ℤ) + (z : ℤ))))]
        · rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ 2 * b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hsub : 2 * b + 1 - 1 - i = 2 * b - i := by omega
          have hsub2 : 2 * b - (2 * b - i) = i := by omega
          rw [PowerSeries.coeff_X_pow_mul', hsub, ite_eq_left (Nat.sub_le (2 * b) i), hsub2]
      · intro i _ hi
        have hgt : ¬ i ≤ 2 * b := by
          rw [Finset.mem_range] at hi
          omega
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hgt, mul_zero, zero_smul]
    -- Match the `antidiagonal (2 * b)` sum with the coefficient of the RHS Laurent polynomial.
    have hRHS_expand :
        let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
        ((PowerSeries.coeff (2 * b) (stationaryPhase R ^ j *
            PowerSeries.rescale t (PowerSeries.exp R)) : R) : A) =
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
            (((ab.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ ab.2 * PowerSeries.coeff ab.1 fℂ) •
              (LaurentPolynomial.C (ρ_C ^ ab.2) * LaurentPolynomial.T (-(ab.2 : ℤ)))) := by
      intro t
      have ht_eq : t = algebraMap ℂ R (c_γ - (k : ℂ)) + (-(ρ * ↑(z⁻¹ : Rˣ))) := by
        dsimp only [t, c_γ]
        rw [sub_eq_add_neg]
        congr 1
        rw [IsScalarTower.algebraMap_apply ℚ ℂ R]
        congr 1
        simp only [eq_ratCast, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
          Rat.cast_ofNat, Rat.cast_intCast]
      have hexpR : PowerSeries.rescale (algebraMap ℂ R (c_γ - (k : ℂ))) (PowerSeries.exp R) *
          PowerSeries.rescale (-(ρ * ↑(z⁻¹ : Rˣ))) (PowerSeries.exp R) =
          PowerSeries.rescale (algebraMap ℂ R (c_γ - (k : ℂ)) + -(ρ * ↑(z⁻¹ : Rˣ)))
            (PowerSeries.exp R) :=
        PowerSeries.exp_mul_exp_eq_exp_add (A := R) _ _
      have hrescaleR : PowerSeries.map (algebraMap ℂ R)
          (PowerSeries.rescale (c_γ - (k : ℂ)) (PowerSeries.exp ℂ)) =
          PowerSeries.rescale (algebraMap ℂ R (c_γ - (k : ℂ))) (PowerSeries.exp R) :=
        rescale_exp_map_complex (c_γ - (k : ℂ))
      have hpsR : stationaryPhase R ^ j * PowerSeries.rescale t (PowerSeries.exp R) =
          PowerSeries.map (algebraMap ℂ R) fℂ *
            PowerSeries.rescale (-(ρ * ↑(z⁻¹ : Rˣ))) (PowerSeries.exp R) := by
        rw [ht_eq, ← hexpR, ← mul_assoc,
          ← stationaryPhase_map_complex, ← hrescaleR, ← map_pow, ← map_mul]
      have hcoe_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → R),
          ((∑ x ∈ s, f x : R) : A) = ∑ x ∈ s, (f x : A) := fun s f =>
        map_sum (Subalgebra.center ℂ A).val f s
      rw [hpsR, PowerSeries.coeff_mul, hcoe_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Subalgebra.coe_mul, Subalgebra.coe_mul, halg_val, halg_q,
        show (-(ρ * ↑(z⁻¹ : Rˣ))) ^ ab.2 =
          (algebraMap ℂ R ((-1 : ℂ) ^ ab.2)) * (ρ ^ ab.2 * (↑(z⁻¹ : Rˣ) : R) ^ ab.2) by
          rw [map_pow, map_neg, map_one]
          exact (neg_pow (ρ * ↑(z⁻¹ : Rˣ)) ab.2).trans
            (congrArg ((-1 : R) ^ ab.2 * ·) (mul_pow ρ (↑(z⁻¹ : Rˣ) : R) ab.2)),
        Subalgebra.coe_mul, halg_val, Subalgebra.coe_mul, Subalgebra.coe_pow,
        Subalgebra.coe_pow, hzi_val, hT_pow]
      change LaurentPolynomial.C (PowerSeries.coeff ab.1 fℂ • (1 : H)) *
        (LaurentPolynomial.C (((-1 : ℂ) ^ ab.2) • (1 : H)) *
          (LaurentPolynomial.C ρ_C ^ ab.2 * LaurentPolynomial.T ((ab.2 : ℤ) * -1)) *
          LaurentPolynomial.C ((((1 / (ab.2.factorial : ℚ) : ℚ) : ℂ)) • (1 : H))) = _
      rw [← map_pow LaurentPolynomial.C, mul_neg_one]
      have hC_comm : LaurentPolynomial.T (-(ab.2 : ℤ)) *
          LaurentPolynomial.C (((1 / (ab.2.factorial : ℚ) : ℚ) : ℂ) • (1 : H)) =
          LaurentPolynomial.C (((1 / (ab.2.factorial : ℚ) : ℚ) : ℂ) • (1 : H)) *
            LaurentPolynomial.T (-(ab.2 : ℤ)) :=
        (LaurentPolynomial.commute_T _ _).eq
      simp only [mul_assoc, hC_comm]
      simp only [← mul_assoc]
      rw [← map_mul LaurentPolynomial.C, ← map_mul LaurentPolynomial.C,
        ← map_mul LaurentPolynomial.C, ← smul_mul_assoc, hC_smul]
      congr 2
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul]
      congr 1
      push_cast
      rw [one_div]
      ring
    -- Now combine everything for this `(b, j)`.
    have hcoeff_RHS : term b j l =
        (scale ^ (-(o + (n : ℤ))) * (j.factorial : ℂ)⁻¹ * (1 - (r : ℂ)) ^ k *
          (Nat.doubleFactorial (2 * b - 1) : ℂ) * (-1 : ℂ) ^ j) •
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
          ((ab.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ ab.2 * PowerSeries.coeff ab.1 fℂ) •
            (ρ_C ^ ab.2 * (y l).coeff (p - (b : ℤ) + (j : ℤ) + (ab.2 : ℤ))) := by
      dsimp only [term]
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
        halg_q, Subalgebra.coe_pow, Subalgebra.coe_pow, hz_val, hT_pow,
        show (↑(-(↑(z⁻¹ : Rˣ) : R)) : A) = (-1 : ℂ) • LaurentPolynomial.T (-1) by
          rw [Subalgebra.coe_neg, hzi_val, neg_one_smul],
        smul_pow, hT_pow, hRHS_expand]
      simp only [mul_one, mul_neg_one, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
        Finset.mul_sum, hcoeff_finset_sum]
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      simp only [mul_assoc]
      rw [LaurentPolynomial.coeff_C_mul, hT_mul_coeff, hT_mul_coeff, LaurentPolynomial.coeff_C_mul,
        hT_mul_coeff, Algebra.smul_mul_assoc, one_mul, smul_smul, smul_smul, smul_smul, smul_smul]
      have hidx : p - -(j : ℤ) - (b : ℤ) - -(ab.2 : ℤ) = p - (b : ℤ) + (j : ℤ) + (ab.2 : ℤ) := by
        ring
      rw [hidx]
      congr 1
      push_cast
      ring
    -- Finally equate the scalar prefactors on LHS and RHS!
    simp only [← hl_cast]
    rw [hsum_i, hcoeff_RHS, smul_smul, smul_smul, heatCoeff_doubleFactorial b scale]
    congr 1
    have hpow_id : (scale⁻¹) ^ b * (-scale) ^ j * ω ^ (-k) =
        scale ^ (-(o + (n : ℤ))) * (1 - (r : ℂ)) ^ k * (-1 : ℂ) ^ j := by
      rw [show (-scale) ^ j = (-1 : ℂ) ^ j * scale ^ j by
        rw [neg_eq_neg_one_mul, mul_pow]]
      rw [← zpow_natCast scale⁻¹, inv_zpow, ← zpow_neg, ← zpow_natCast scale j]
      have hexp_eq : (-(b : ℤ)) + (j : ℤ) = k - (o + (n : ℤ)) := by
        rw [hk_def, hl_cast]
        ring
      calc
        scale ^ (-(b : ℤ)) * ((-1 : ℂ) ^ j * scale ^ (j : ℤ)) * ω ^ (-k)
            = (-1 : ℂ) ^ j * (scale ^ (-(b : ℤ)) * scale ^ (j : ℤ)) * ω ^ (-k) := by ring
        _ = (-1 : ℂ) ^ j * scale ^ (-(b : ℤ) + (j : ℤ)) * ω ^ (-k) := by
              rw [← zpow_add₀ hscale]
        _ = (-1 : ℂ) ^ j * scale ^ (k - (o + (n : ℤ))) * ω ^ (-k) := by rw [hexp_eq]
        _ = (-1 : ℂ) ^ j * (scale ^ k * scale ^ (-(o + (n : ℤ)))) * ω ^ (-k) := by
              rw [sub_eq_add_neg, zpow_add₀ hscale]
        _ = scale ^ (-(o + (n : ℤ))) * (scale ^ k * ω ^ (-k)) * (-1 : ℂ) ^ j := by ring
        _ = scale ^ (-(o + (n : ℤ))) * (((1 - (r : ℂ)) * ω) ^ k * ω ^ (-k)) * (-1 : ℂ) ^ j := rfl
        _ = scale ^ (-(o + (n : ℤ))) * ((1 - (r : ℂ)) ^ k * (ω ^ k * ω ^ (-k))) * (-1 : ℂ) ^ j := by
              rw [mul_zpow (1 - (r : ℂ)) ω k]; ring
        _ = scale ^ (-(o + (n : ℤ))) * (1 - (r : ℂ)) ^ k * (-1 : ℂ) ^ j := by
              rw [← zpow_add₀ hω, add_neg_cancel, zpow_zero, mul_one]
    calc
      (Nat.doubleFactorial (2 * b - 1) : ℂ) * (scale⁻¹) ^ b * (j.factorial : ℂ)⁻¹ *
          ((-scale) ^ j * ω ^ (-k))
          = (j.factorial : ℂ)⁻¹ * (Nat.doubleFactorial (2 * b - 1) : ℂ) *
              ((scale⁻¹) ^ b * (-scale) ^ j * ω ^ (-k)) := by ring
      _ = (j.factorial : ℂ)⁻¹ * (Nat.doubleFactorial (2 * b - 1) : ℂ) *
            (scale ^ (-(o + (n : ℤ))) * (1 - (r : ℂ)) ^ k * (-1 : ℂ) ^ j) := by rw [hpow_id]
      _ = scale ^ (-(o + (n : ℤ))) * (j.factorial : ℂ)⁻¹ * (1 - (r : ℂ)) ^ k *
            (Nat.doubleFactorial (2 * b - 1) : ℂ) * (-1 : ℂ) ^ j := by ring
  -- Rewrite both sides in terms of `term` and reindex the double sum!
  have hLHS :
      (∑ b ∈ Finset.range (3 * n + 1),
        (((2 * scale)⁻¹) ^ b * heatCoeff 0 b) •
        ∑ j ∈ Finset.range M, (j.factorial : ℂ)⁻¹ •
        ∑ i ∈ Finset.range M, (i.factorial : ℂ)⁻¹ •
        (N_op ^ i) (
          if 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ) then
            let L : ℤ := (n : ℤ) - (b : ℤ) + (j : ℤ)
            let k : ℤ := o + L
            (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b),
              PowerSeries.coeff ab.2
                (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
                 (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j *
                 (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i) *
              ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
            (ω ^ (-k) • (y L).coeff (p - (b : ℤ) + (j : ℤ) + (i : ℤ)))
          else 0)) =
      ∑ b ∈ Finset.range (3 * n + 1), ∑ j ∈ Finset.range M,
        if 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ) then term b j ((n : ℤ) - (b : ℤ) + (j : ℤ)).toNat else 0 := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact hstep_bj b hb j hj
  have hRHS :
      (scale ^ (-(o + (n : ℤ))) •
        ∑ j ∈ Finset.range (2 * n + 1), ∑ l ∈ Finset.range (n + 1),
          let b := n + j - l
          let k := o + (l : ℤ)
          let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
          let a := algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
            (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
            (-(↑(z⁻¹ : Rˣ) : R)) ^ j * (z : R) ^ b *
            PowerSeries.coeff (2 * b) (stationaryPhase R ^ j * PowerSeries.rescale t (PowerSeries.exp R))
          (a : A) * y l).coeff p =
      ∑ j ∈ Finset.range (2 * n + 1), ∑ l ∈ Finset.range (n + 1), term (n + j - l) j l := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    rw [hcoeff_finset_sum (Finset.range (2 * n + 1)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff_finset_sum (Finset.range (n + 1)), Finset.smul_sum]
  rw [hLHS, hRHS, Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show 2 * n + 1 ≤ M by omega))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine Finset.sum_bij_ne_zero (fun b _ _ => ((n : ℤ) - (b : ℤ) + (j : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro b hb hne
      by_cases hL : 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ)
      · rw [ite_eq_left hL] at hne
        have h3j : 3 * j ≤ 2 * b := by
          by_contra hlt
          exact hne (hterm_zero_of_lt b j _ (by omega))
        exact Finset.mem_range.mpr (by omega)
      · exact absurd (ite_eq_right hL) hne
    · intro b₁ hb₁ hne₁ b₂ hb₂ hne₂ heq
      have hL1 : 0 ≤ (n : ℤ) - (b₁ : ℤ) + (j : ℤ) := by
        by_contra h; exact hne₁ (ite_eq_right h)
      have hL2 : 0 ≤ (n : ℤ) - (b₂ : ℤ) + (j : ℤ) := by
        by_contra h; exact hne₂ (ite_eq_right h)
      omega
    · intro l hl hne
      have hl_le : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      refine ⟨n + j - l, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have hL : 0 ≤ (n : ℤ) - ((n + j - l : ℕ) : ℤ) + (j : ℤ) := by omega
        have htoNat : ((n : ℤ) - ((n + j - l : ℕ) : ℤ) + (j : ℤ)).toNat = l := by omega
        rw [ite_eq_left hL, htoNat]
        exact hne
      · omega
    · intro b hb hne
      have hL : 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ) := by
        by_contra h; exact hne (ite_eq_right h)
      rw [ite_eq_left hL]
      congr 1
      omega
  · intro j _ hj
    have hj_gt : 2 * n < j := by
      rw [Finset.mem_range] at hj
      omega
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_le : b ≤ 3 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    by_cases hL : 0 ≤ (n : ℤ) - (b : ℤ) + (j : ℤ)
    · rw [ite_eq_left hL]
      exact hterm_zero_of_lt b j _ (by omega)
    · exact ite_eq_right hL

/-- Abstract finite Gaussian moment on a `ℂ`-algebra `H` with central element `ρ_C`. -/
def abstractGaussianMoment
    {H : Type} [Ring H] [Algebra ℂ H]
    (ρ_C : H) (hρ_comm : ∀ x : H, Commute x ρ_C)
    (r : ℕ) (ω : ℂ) (o n : ℤ)
    (y : ℤ → LaurentPolynomial H) : LaurentPolynomial H :=
  let A := LaurentPolynomial H
  let R : Type := ↥(Subalgebra.center ℂ A)
  letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let u : Aˣ := LaurentPolynomial.genericUnit H
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  let ρ : R := ⟨LaurentPolynomial.C ρ_C, laurentPolynomial_C_mem_center ρ_C hρ_comm⟩
  let scale : ℂ := (1 - (r : ℂ)) * ω
  if n < 0 then 0 else
    scale ^ (-(o + n)) •
      ∑ i ∈ Finset.range (2 * n.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1),
        let b := n.toNat + i - l
        let k := o + (l : ℤ)
        let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
        let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
          (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
          (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
          PowerSeries.coeff (2 * b) (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
        (a : A) * y l

/-- Defining equation of `abstractGaussianMoment`. -/
theorem abstractGaussianMoment_def
    {H : Type} [Ring H] [Algebra ℂ H]
    (ρ_C : H) (hρ_comm : ∀ x : H, Commute x ρ_C)
    (r : ℕ) (ω : ℂ) (o n : ℤ)
    (y : ℤ → LaurentPolynomial H) :
    abstractGaussianMoment ρ_C hρ_comm r ω o n y = (
      let A := LaurentPolynomial H
      let R : Type := ↥(Subalgebra.center ℂ A)
      letI : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
      let u : Aˣ := LaurentPolynomial.genericUnit H
      let z : Rˣ :=
        ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
            rw [LaurentPolynomial.genericUnit_val]
            exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
         ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
            rw [LaurentPolynomial.genericUnit_inv]
            exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
         Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
      let ρ : R := ⟨LaurentPolynomial.C ρ_C, laurentPolynomial_C_mem_center ρ_C hρ_comm⟩
      let scale : ℂ := (1 - (r : ℂ)) * ω
      if n < 0 then 0 else
        scale ^ (-(o + n)) •
          ∑ i ∈ Finset.range (2 * n.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1),
            let b := n.toNat + i - l
            let k := o + (l : ℤ)
            let t := algebraMap ℚ R (1 - ((r + 1 : ℕ) : ℚ) / 2 - (k : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
            let a := algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (1 - (r : ℚ)) ^ k *
              (Nat.doubleFactorial (2 * b - 1) : ℚ)) *
              (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ b *
              PowerSeries.coeff (2 * b) (stationaryPhase R ^ i * PowerSeries.rescale t (PowerSeries.exp R))
            (a : A) * y l) := by rfl

end MomentMatch

end HodgeAtoms
