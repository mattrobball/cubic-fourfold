module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Submodule.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.MvPolynomial.Basic

public section

namespace HodgeAtoms


/-- The homogeneous Laurent submodule of degree `w` (the `GL` of a Laurent completion
presentation, copied so the tower below is definitionally the presentation tower). -/
noncomputable def laurentHomogSubmodule (degA : ℤ) (w : ℤ) :
    Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) :=
  { carrier := {f | ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
        (j : ℤ) * 2 + k * degA = w}
    add_mem' := fun {f g} hf hg k j hne => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hne
      by_cases h1 : (f.coeff k).coeff j = 0
      · rw [h1, zero_add] at hne; exact hg k j hne
      · exact hf k j h1
    zero_mem' := fun k j hne => by simp at hne
    smul_mem' := fun r {f} hf k j hne => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_smul_apply] at hne
      exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) }

/-- The Laurent ideal submodule `IL n` (coefficients in `a`-exponents `< n` vanish). -/
noncomputable def laurentIdealSubmodule (n : ℕ) :
    Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) :=
  { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
    add_mem' := fun {f g} hf hg k hk => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
    zero_mem' := fun k _ => by simp
    smul_mem' := fun r {f} hf k hk => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] }

/-- The quotient tower submodules `KL w n` of a Laurent completion presentation. -/
noncomputable def laurentKL (degA : ℤ) (w : ℤ) (n : ℕ) :
    Submodule ℂ (laurentHomogSubmodule degA w) :=
  (laurentIdealSubmodule n).comap (laurentHomogSubmodule degA w).subtype

theorem laurentKL_antitone (degA : ℤ) (w : ℤ) : Antitone (laurentKL degA w) :=
  fun _ _ hnm => Submodule.comap_mono (fun _ hx k hk =>
    hx k (lt_of_lt_of_le hk (Nat.cast_le.mpr hnm)))

/-- The quotient tower of a Laurent completion presentation at degree `w`, as a named tower
so that dot notation (`.lim`, `.limπ`, `.transition`) elaborates with the tower fixed. -/
noncomputable abbrev laurentTower (degA : ℤ) (w : ℤ) : TauCeti.ModuleTower.{0} ℂ :=
  @TauCeti.ModuleTower.quotients ℂ _ (laurentHomogSubmodule degA w) _ _ (laurentKL degA w)
    (laurentKL_antitone degA w)

/-- A compatible family of classes ⟨P n⟩ in the Laurent quotient tower is an element of the
inverse limit, read componentwise. -/
theorem exists_lim_quotientsπ (degA : ℤ) (w : ℤ)
    (P : ℕ → LaurentPolynomial (Polynomial ℂ))
    (hPmem : ∀ n, P n ∈ laurentHomogSubmodule degA w)
    (hclass : ∀ n : ℕ, TauCeti.ModuleTower.quotientsπ (laurentKL degA w)
        (laurentKL_antitone degA w) n
        (⟨P (n + 1), hPmem (n + 1)⟩ : laurentHomogSubmodule degA w) =
      TauCeti.ModuleTower.quotientsπ (laurentKL degA w) (laurentKL_antitone degA w) n
        (⟨P n, hPmem n⟩ : laurentHomogSubmodule degA w)) :
    ∃ ξ : (laurentTower degA w).lim,
      ∀ n, (laurentTower degA w).limπ n ξ =
        TauCeti.ModuleTower.quotientsπ (laurentKL degA w)
          (laurentKL_antitone degA w) n (⟨P n, hPmem n⟩ : laurentHomogSubmodule degA w) :=
  ⟨⟨(fun n => @TauCeti.ModuleTower.quotientsπ ℂ _ (laurentHomogSubmodule degA w) _ _
      (laurentKL degA w) (laurentKL_antitone degA w) n
      (⟨P n, hPmem n⟩ : laurentHomogSubmodule degA w) : (laurentTower degA w).Product),
    (TauCeti.ModuleTower.mem_lim (laurentTower degA w)).mpr (fun n =>
      (TauCeti.ModuleTower.transition_quotientsπ _ _ _ _).trans (hclass n))⟩,
    fun n => TauCeti.ModuleTower.limπ_apply _ _ _⟩

/-- Prescribed coefficients in a graded Laurent completion: a coefficient function supported
in one degree `w`, finite below every precision, is read off by an element of the degree-`w`
piece. The truncations are finite Laurent polynomials; their classes form a compatible tower
element, and `coefficient_eq` reads the prescribed value at precision `k.toNat + 1`. -/
theorem exists_coefficient_eq_of_forall_finite {degA : ℤ} {K0 : Type} [CommRing K0]
    [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (w : ℤ) (coeff : ℕ → ℤ → ℂ)
    (hdeg : ∀ j k, coeff j k ≠ 0 → (j : ℤ) * 2 + k * degA = w)
    (hfin : ∀ m : ℕ, ∃ s : Finset (ℕ × ℤ), ∀ j k, coeff j k ≠ 0 → k < (m : ℤ) → (j, k) ∈ s) :
    ∃ x : G w, ∀ j k, p.coefficient j k (x : K0) = coeff j k := by
  classical
  choose s hs using hfin
  let P : ℕ → LaurentPolynomial (Polynomial ℂ) := fun m =>
    ∑ jk ∈ s m, AddMonoidAlgebra.single jk.2
      (Polynomial.C (coeff jk.1 jk.2) * Polynomial.X ^ jk.1)
  have hPcoeff : ∀ m j k, ((P m).coeff k).coeff j =
      if (j, k) ∈ s m then coeff j k else 0 := by
    intro m j k
    have hterm : ∀ jk : ℕ × ℤ,
        ((AddMonoidAlgebra.single jk.2
          (Polynomial.C (coeff jk.1 jk.2) * Polynomial.X ^ jk.1)).coeff k).coeff j =
        if jk = (j, k) then coeff j k else 0 := by
      intro jk
      simp only [AddMonoidAlgebra.coeff_single_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h2 : jk.2 = k
      · by_cases h1 : jk.1 = j
        · have hjeq : jk = (j, k) := Prod.ext h1 h2
          subst hjeq
          simp
        · have hne : jk ≠ (j, k) := fun h => h1 (by rw [h])
          simp [h2, h1, Ne.symm h1, hne]
      · have hne : jk ≠ (j, k) := fun h => h2 (by rw [h])
        simp [h2, hne]
    have hsum : ∀ t : Finset (ℕ × ℤ),
        ((∑ jk ∈ t, AddMonoidAlgebra.single jk.2
          (Polynomial.C (coeff jk.1 jk.2) * Polynomial.X ^ jk.1)).coeff k).coeff j =
        ∑ jk ∈ t, ((AddMonoidAlgebra.single jk.2
          (Polynomial.C (coeff jk.1 jk.2) * Polynomial.X ^ jk.1)).coeff k).coeff j := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t hat iht =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Polynomial.coeff_add, iht]
    rw [show P m = ∑ jk ∈ s m, AddMonoidAlgebra.single jk.2
        (Polynomial.C (coeff jk.1 jk.2) * Polynomial.X ^ jk.1) from rfl, hsum]
    by_cases hmem : (j, k) ∈ s m
    · rw [Finset.sum_eq_single_of_mem (j, k) hmem (fun jk _ hjk => by
        rw [hterm jk, if_neg hjk]), hterm (j, k)]
      simp [hmem]
    · rw [Finset.sum_eq_zero (fun jk hjk => by
        rw [hterm jk]
        exact if_neg (fun h => hmem (by subst h; exact hjk)))]
      simp [hmem]
  have hPcoeff' : ∀ (m : ℕ) (j : ℕ) (k : ℤ), k < (m : ℤ) →
      ((P m).coeff k).coeff j = coeff j k := by
    intro m j k hk
    rw [hPcoeff]
    by_cases h0 : coeff j k = 0
    · simp [h0]
    · simp [hs m j k h0 hk]
  have hPmem : ∀ m, P m ∈ laurentHomogSubmodule degA w := by
    intro m k j hne
    rw [hPcoeff] at hne
    split_ifs at hne with hm
    · exact hdeg j k hne
    · simp at hne
  have hclass : ∀ n : ℕ, TauCeti.ModuleTower.quotientsπ (laurentKL degA w)
        (laurentKL_antitone degA w) n
        (⟨P (n + 1), hPmem (n + 1)⟩ : laurentHomogSubmodule degA w) =
      TauCeti.ModuleTower.quotientsπ (laurentKL degA w) (laurentKL_antitone degA w) n
        (⟨P n, hPmem n⟩ : laurentHomogSubmodule degA w) := by
    intro n
    rw [TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff]
    show (P (n + 1) - P n) ∈ laurentIdealSubmodule n
    intro k hk
    ext j
    show ((P (n + 1)).coeff k).coeff j - ((P n).coeff k).coeff j = 0
    rw [hPcoeff' (n + 1) j k (lt_of_lt_of_le hk (by exact_mod_cast Nat.le_succ n)),
      hPcoeff' n j k hk, sub_self]
  obtain ⟨ξ, hξ⟩ := exists_lim_quotientsπ degA w P hPmem hclass
  refine ⟨p.degreeEquiv w ξ, fun j k => ?_⟩
  by_cases hw : w = (j : ℤ) * 2 + k * degA
  · subst hw
    have hrep : ξ.1 (k.toNat + 1) =
        TauCeti.ModuleTower.quotientsπ (laurentKL degA ((j : ℤ) * 2 + k * degA))
          (laurentKL_antitone degA ((j : ℤ) * 2 + k * degA)) (k.toNat + 1)
          (⟨P (k.toNat + 1), hPmem _⟩ : laurentHomogSubmodule degA ((j : ℤ) * 2 + k * degA)) :=
      (TauCeti.ModuleTower.limπ_apply _ _ _).symm.trans (hξ (k.toNat + 1))
    rw [p.coefficient_eq j k ξ
      (⟨P (k.toNat + 1), hPmem _⟩ : laurentHomogSubmodule degA ((j : ℤ) * 2 + k * degA)) hrep]
    exact hPcoeff' _ j k (by omega)
  · have h0 : coeff j k = 0 := by
      by_contra hc
      exact hw (hdeg j k hc).symm
    rw [h0]
    exact p.coefficient_eq_zero j k w ξ hw

/-- Finiteness below every precision for a coefficient function supported in one degree:
when `degA < 0`, the pairs `(j, k)` of degree `w` with `k < m` and nonzero coefficient form a
finite set, bounded explicitly by `j < |w| + m * |degA| + 1` and `-|w| ≤ k`. -/
theorem finite_pairs_of_degree_eq {degA : ℤ} (hdegA : degA < 0) (w : ℤ)
    (coeff : ℕ → ℤ → ℂ)
    (hdeg : ∀ j k, coeff j k ≠ 0 → (j : ℤ) * 2 + k * degA = w) (m : ℕ) :
    ∃ s : Finset (ℕ × ℤ), ∀ j k, coeff j k ≠ 0 → k < (m : ℤ) → (j, k) ∈ s := by
  classical
  refine ⟨(Finset.range (w.natAbs + m * degA.natAbs + 1)) ×ˢ
    (Finset.Icc (-(w.natAbs : ℤ)) ((m : ℤ) - 1)), fun j k hc hk => ?_⟩
  have hdegeq := hdeg j k hc
  have hDpos : (0 : ℤ) < (degA.natAbs : ℤ) := by
    exact_mod_cast Int.natAbs_pos.mpr (ne_of_lt hdegA)
  have hD : degA = -((degA.natAbs : ℕ) : ℤ) := by omega
  have hkD1 : k * (degA.natAbs : ℤ) ≤ (m : ℤ) * (degA.natAbs : ℤ) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) - k by omega)
      (show (0 : ℤ) ≤ (degA.natAbs : ℤ) by positivity)]
  have hkD2 : -(w.natAbs : ℤ) ≤ k * (degA.natAbs : ℤ) := by
    have hw : w ≤ (w.natAbs : ℤ) := Int.le_natAbs
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le _
    rw [hD] at hdegeq
    nlinarith [hdegeq]
  have hk_low : -(w.natAbs : ℤ) ≤ k := by
    by_contra hcon
    push_neg at hcon
    have hkD3 : k * (degA.natAbs : ℤ) ≤ k := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (degA.natAbs : ℤ) - 1 by omega)
        (show (0 : ℤ) ≤ -k by omega)]
    omega
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨?_, hk_low, by omega⟩
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le _
  have hw : w ≤ (w.natAbs : ℤ) := Int.le_natAbs
  rw [hD] at hdegeq
  have hjbound : (j : ℤ) < (w.natAbs : ℤ) + (m : ℤ) * (degA.natAbs : ℤ) + 1 := by
    nlinarith [hkD1, hdegeq]
  exact_mod_cast hjbound

/-- Coefficient shift by a Laurent monomial: the coefficient of `z^j a^k` in
`polyMap(z^j0 a^k0) * h` is the coefficient of `z^(j-j0) a^(k-k0)` in `h` (and zero when
`j < j0`), for `h` homogeneous of degree `v` and `degA < 0`. Proved through
`product_truncation` at precision `k.toNat + 1`, with representatives bounded below using
`degA < 0`. -/
theorem coefficient_polynomialMap_monomial_mul {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (j0 : ℕ) (k0 : ℤ) (j : ℕ) (k : ℤ) (v : ℤ) (h : K0) (hh : h ∈ G v) :
    p.coefficient j k
        (p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ j0) * LaurentPolynomial.T k0) * h) =
      if j0 ≤ j then p.coefficient (j - j0) (k - k0) h else 0 := by
  classical
  set a : LaurentPolynomial (Polynomial ℂ) :=
    LaurentPolynomial.C (Polynomial.X ^ j0) * LaurentPolynomial.T k0 with ha
  have ha_eq : a = AddMonoidAlgebra.single k0 (Polynomial.X ^ j0) := by
    ext k'
    simp [ha, LaurentPolynomial.coeff_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
  set u0 : ℤ := (j0 : ℤ) * 2 + k0 * degA with hu0
  have ha_mem : a ∈ laurentHomogSubmodule degA u0 := by
    intro k' j' hne
    rw [ha_eq, AddMonoidAlgebra.coeff_single_apply] at hne
    split_ifs at hne with h1
    · rw [Polynomial.coeff_X_pow] at hne
      split_ifs at hne with h2
      · subst h1; subst h2; rw [hu0]
      · simp at hne
    · simp at hne
  have haG : p.polynomialMap a ∈ G u0 := by
    show p.polynomialMap (⟨a, ha_mem⟩ : laurentHomogSubmodule degA u0) ∈ G u0
    rw [p.polynomialMap_eq u0 ⟨a, ha_mem⟩]
    exact (p.degreeEquiv u0 _).2
  have hprod_mem : p.polynomialMap a * h ∈ G (u0 + v) :=
    p.mul_mem u0 v ⟨p.polynomialMap a, haG⟩ ⟨h, hh⟩
  set y := (p.degreeEquiv v).symm ⟨h, hh⟩ with hy
  have hy_apply : p.degreeEquiv v y = ⟨h, hh⟩ := LinearEquiv.apply_symm_apply _ _
  have hycoe : ((p.degreeEquiv v y : G v) : K0) = h := congrArg Subtype.val hy_apply
  set m1 : ℕ := (-k0).toNat with hm1
  have hsurj : Function.Surjective (@TauCeti.ModuleTower.quotientsπ ℂ _
      (laurentHomogSubmodule degA v) _ _ (laurentKL degA v) (laurentKL_antitone degA v)
      ((k.toNat + 1) + m1)) :=
    TauCeti.ModuleTower.quotientsπ_surjective _ _ _
  obtain ⟨b, hb⟩ := hsurj ((laurentTower degA v).limπ ((k.toNat + 1) + m1) y)
  have hb_mem : ∀ k' j', (((b : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff j' ≠ 0) →
      (j' : ℤ) * 2 + k' * degA = v := fun k' j' hj' => b.2 k' j' hj'
  have hb_bound : ∀ k' : ℤ, k' < -(v.natAbs : ℤ) →
      (b : LaurentPolynomial (Polynomial ℂ)).coeff k' = 0 := by
    intro k' hk'
    by_contra hne
    obtain ⟨j', hj'⟩ : ∃ j', ((b : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff j' ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hne (Polynomial.ext fun j' => by rw [hc j']; simp)
    have hdeg := hb_mem k' j' hj'
    have hnn : (0 : ℤ) ≤ (v.natAbs : ℤ) := by exact_mod_cast Nat.zero_le _
    have hv1 : v ≤ (v.natAbs : ℤ) := Int.le_natAbs
    have hj0 : (0 : ℤ) ≤ (j' : ℤ) := by exact_mod_cast Nat.zero_le _
    have hprod : -k' ≤ k' * degA := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ -k' by omega) (show (0 : ℤ) ≤ -degA - 1 by omega)]
    omega
  have ha_bound : ∀ k' : ℤ, k' < -(m1 : ℤ) → a.coeff k' = 0 := by
    intro k' hk'
    have hle : -k0 ≤ (m1 : ℤ) := by rw [hm1]; omega
    rw [ha_eq, AddMonoidAlgebra.coeff_single_apply]
    exact if_neg (fun h => by omega)
  have hab : (a * (b : LaurentPolynomial (Polynomial ℂ))) ∈
      laurentHomogSubmodule degA (u0 + v) := by
    intro k' j' hne
    rw [ha_eq, show k' = k0 + (k' - k0) by ring, AddMonoidAlgebra.coeff_single_mul_add,
      Polynomial.coeff_X_pow_mul'] at hne
    by_cases hjj : j0 ≤ j'
    · rw [if_pos hjj] at hne
      have hbdeg := hb_mem (k' - k0) (j' - j0) hne
      rw [Nat.cast_sub hjj] at hbdeg
      show (j' : ℤ) * 2 + k' * degA = u0 + v
      rw [hu0]
      linear_combination hbdeg
    · rw [if_neg hjj] at hne
      simp at hne
  have hpoly : ((p.degreeEquiv u0
        (@TauCeti.ModuleTower.toLimQuotients ℂ _ (laurentHomogSubmodule degA u0) _ _ (laurentKL degA u0) (laurentKL_antitone degA u0)
          ⟨a, ha_mem⟩) : G u0) : K0) = p.polynomialMap a :=
    (p.polynomialMap_eq u0 ⟨a, ha_mem⟩).symm
  have hxy : ((p.degreeEquiv u0
        (@TauCeti.ModuleTower.toLimQuotients ℂ _ (laurentHomogSubmodule degA u0) _ _ (laurentKL degA u0) (laurentKL_antitone degA u0)
          ⟨a, ha_mem⟩) : G u0) : K0) *
      ((p.degreeEquiv v y : G v) : K0) ∈ G (u0 + v) := by
    rw [hpoly, hycoe]
    exact hprod_mem
  have hrep_y : y.1 ((k.toNat + 1) + m1) =
      TauCeti.ModuleTower.quotientsπ (laurentKL degA v) (laurentKL_antitone degA v)
        ((k.toNat + 1) + m1) b :=
    (TauCeti.ModuleTower.limπ_apply _ _ _).symm.trans hb.symm
  have hpt := p.product_truncation u0 v
    (@TauCeti.ModuleTower.toLimQuotients ℂ _ (laurentHomogSubmodule degA u0) _ _ (laurentKL degA u0) (laurentKL_antitone degA u0)
      ⟨a, ha_mem⟩)
    y (k.toNat + 1) m1 (v.natAbs) ⟨a, ha_mem⟩ b hab hxy ha_bound hb_bound
    (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _) hrep_y
  by_cases hdegmatch : (j : ℤ) * 2 + k * degA = u0 + v
  · set xprod := (p.degreeEquiv (u0 + v)).symm ⟨p.polynomialMap a * h, hprod_mem⟩ with hxprod
    have hsub : (⟨((p.degreeEquiv u0
          (@TauCeti.ModuleTower.toLimQuotients ℂ _ (laurentHomogSubmodule degA u0) _ _ (laurentKL degA u0) (laurentKL_antitone degA u0)
            ⟨a, ha_mem⟩) : G u0) : K0) *
        ((p.degreeEquiv v y : G v) : K0), hxy⟩ : G (u0 + v)) =
        ⟨p.polynomialMap a * h, hprod_mem⟩ := by
      apply Subtype.ext
      simp only [Subtype.coe_mk]
      rw [hpoly, hycoe]
    rw [hsub] at hpt
    have hpt2 : xprod.1 (k.toNat + 1) =
        TauCeti.ModuleTower.quotientsπ (laurentKL degA (u0 + v))
          (laurentKL_antitone degA (u0 + v)) (k.toNat + 1)
          (⟨a * (b : LaurentPolynomial (Polynomial ℂ)), hab⟩ :
            laurentHomogSubmodule degA (u0 + v)) := hpt
    have hkey : ∀ (w2 : ℤ) (hw : w2 = (j : ℤ) * 2 + k * degA)
        (x : (laurentTower degA w2).lim) (f : laurentHomogSubmodule degA w2),
        x.1 (k.toNat + 1) = TauCeti.ModuleTower.quotientsπ (laurentKL degA w2)
          (laurentKL_antitone degA w2) (k.toNat + 1) f →
        p.coefficient j k ((p.degreeEquiv w2 x) : K0) =
          (((f : LaurentPolynomial (Polynomial ℂ)).coeff k).coeff j) := by
      intro w2 hw x f hx
      cases hw
      exact p.coefficient_eq j k x f hx
    have hcomp : p.coefficient j k (p.polynomialMap a * h) =
        ((a * (b : LaurentPolynomial (Polynomial ℂ))).coeff k).coeff j := by
      have hc := hkey (u0 + v) hdegmatch.symm xprod ⟨a * (b : LaurentPolynomial (Polynomial ℂ)), hab⟩
        hpt2
      rw [hxprod, LinearEquiv.apply_symm_apply] at hc
      exact hc
    rw [hcomp]
    by_cases hjj : j0 ≤ j
    · rw [if_pos hjj]
      have hvdeg : v = ((j - j0 : ℕ) : ℤ) * 2 + (k - k0) * degA := by
        rw [Nat.cast_sub hjj]
        have hdeg2 := hdegmatch
        rw [hu0] at hdeg2
        linear_combination -hdeg2
      have hle : (k - k0).toNat + 1 ≤ (k.toNat + 1) + m1 := by
        rw [hm1]
        omega
      have hrep_b : y.1 ((k - k0).toNat + 1) =
          TauCeti.ModuleTower.quotientsπ (laurentKL degA v) (laurentKL_antitone degA v)
            ((k - k0).toNat + 1) b :=
        (TauCeti.ModuleTower.limπ_apply _ _ _).symm.trans
          (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hle hb).symm
      have hkey2 : ∀ (w2 : ℤ) (hw : w2 = ((j - j0 : ℕ) : ℤ) * 2 + (k - k0) * degA)
          (x : (laurentTower degA w2).lim) (f : laurentHomogSubmodule degA w2),
          x.1 ((k - k0).toNat + 1) = TauCeti.ModuleTower.quotientsπ (laurentKL degA w2)
            (laurentKL_antitone degA w2) ((k - k0).toNat + 1) f →
          p.coefficient (j - j0) (k - k0) ((p.degreeEquiv w2 x) : K0) =
            (((f : LaurentPolynomial (Polynomial ℂ)).coeff (k - k0)).coeff (j - j0)) := by
        intro w2 hw x f hx
        cases hw
        exact p.coefficient_eq (j - j0) (k - k0) x f hx
      have hch := hkey2 v hvdeg y b hrep_b
      rw [hy_apply] at hch
      rw [ha_eq, show k = k0 + (k - k0) by ring, AddMonoidAlgebra.coeff_single_mul_add,
        Polynomial.coeff_X_pow_mul', if_pos hjj, show k0 + (k - k0) - k0 = k - k0 by ring]
      exact hch.symm
    · rw [if_neg hjj, ha_eq, show k = k0 + (k - k0) by ring,
        AddMonoidAlgebra.coeff_single_mul_add, Polynomial.coeff_X_pow_mul', if_neg hjj]
  · have hL : p.coefficient j k (p.polynomialMap a * h) = 0 := by
      have hc := p.coefficient_eq_zero j k (u0 + v)
        ((p.degreeEquiv (u0 + v)).symm ⟨p.polynomialMap a * h, hprod_mem⟩)
        (fun h0 => hdegmatch h0.symm)
      simpa only [LinearEquiv.apply_symm_apply, Subtype.coe_mk] using hc
    rw [hL]
    by_cases hjj : j0 ≤ j
    · rw [if_pos hjj]
      have hc := p.coefficient_eq_zero (j - j0) (k - k0) v
        ((p.degreeEquiv v).symm ⟨h, hh⟩) (by
          intro heq
          apply hdegmatch
          rw [hu0]
          rw [Nat.cast_sub hjj] at heq
          linear_combination -heq)
      simpa only [LinearEquiv.apply_symm_apply, Subtype.coe_mk] using hc.symm
    · rw [if_neg hjj]

/-- Coefficient shift by a Laurent monomial for an arbitrary (not necessarily homogeneous)
element, by decomposition into homogeneous components. -/
theorem coefficient_polynomialMap_monomial_mul_general {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (j0 : ℕ) (k0 : ℤ) (j : ℕ) (k : ℤ) (h : K0) :
    p.coefficient j k
        (p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ j0) * LaurentPolynomial.T k0) * h) =
      if j0 ≤ j then p.coefficient (j - j0) (k - k0) h else 0 := by
  classical
  by_cases hjj : j0 ≤ j
  · rw [if_pos hjj]
    obtain ⟨c, rfl⟩ := p.isInternal.2 h
    rw [← DirectSum.sum_support_of c, map_sum, Finset.mul_sum, map_sum, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact Finset.sum_congr rfl fun w _ => by
      rw [coefficient_polynomialMap_monomial_mul hdegA p j0 k0 j k w ((c w : G w) : K0) (c w).2,
        if_pos hjj]
  · rw [if_neg hjj]
    obtain ⟨c, rfl⟩ := p.isInternal.2 h
    rw [← DirectSum.sum_support_of c, map_sum, Finset.mul_sum, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    apply Finset.sum_eq_zero
    intro w _
    rw [coefficient_polynomialMap_monomial_mul hdegA p j0 k0 j k w ((c w : G w) : K0) (c w).2,
      if_neg hjj]

/-- Coefficient of `1` in a graded Laurent completion: `1` at `(0, 0)` and `0` elsewhere. -/
theorem laurentCoefficient_one
    {degA : ℤ} {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G) (j : ℕ) (k : ℤ) :
    p.coefficient j k (1 : K0) = if j = 0 ∧ k = 0 then 1 else 0 := by
  have h1 : (1 : K0) = p.polynomialMap (1 : LaurentPolynomial (Polynomial ℂ)) :=
    (map_one p.polynomialMap).symm
  rw [h1]
  have hf : ∀ (k' : ℤ) (j' : ℕ),
      ((1 : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff j' ≠ 0 →
        (j' : ℤ) * 2 + k' * degA = 0 := by
    intro k' j' hne
    have hk0 : k' = 0 := by
      by_contra hk
      simp [LaurentPolynomial.coeff_one, hk] at hne
    subst hk0
    have hj0 : j' = 0 := by
      by_contra hj
      simp [LaurentPolynomial.coeff_one, Polynomial.coeff_one, hj] at hne
    subst hj0
    simp
  have h :=
    BlowupCoefficientRings.LaurentCompletionPresentation.coefficient_polynomialMap_of_homogeneous
      p 0 (1 : LaurentPolynomial (Polynomial ℂ)) hf j k
  rw [h, LaurentPolynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp [Polynomial.coeff_one]
  · simp [hk]

/-- From `τ * (1 - z^n a^2) = 1` in a graded Laurent completion with `degA < 0` and `n > 0`,
ray coefficients and finite `DirectSum` support force `degA = -n`. -/
theorem degA_eq_of_mul_one_sub_zpow_asq_eq_one {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (n : ℕ) (hn : 0 < n) (τ : K0)
    (hτ : τ * (1 - p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ n) * LaurentPolynomial.T 2)) =
      1) :
    degA = -n := by
  classical
  set u : K0 :=
    p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ n) * LaurentPolynomial.T 2) with hu
  have hτ' : τ - τ * u = 1 := by
    convert hτ using 1
    rw [mul_sub, mul_one]
  have hcoeff : ∀ j k,
      p.coefficient j k τ -
          (if n ≤ j then p.coefficient (j - n) (k - 2) τ else 0) =
        if j = 0 ∧ k = 0 then 1 else 0 := by
    intro j k
    have h1 := laurentCoefficient_one p j k
    have hcongr := congrArg (fun x => p.coefficient j k x) hτ'
    rw [map_sub, h1] at hcongr
    have hshift :
        p.coefficient j k (τ * u) =
          if n ≤ j then p.coefficient (j - n) (k - 2) τ else 0 := by
      rw [hu, mul_comm τ]
      exact coefficient_polynomialMap_monomial_mul_general hdegA p n 2 j k τ
    rw [hshift] at hcongr
    exact hcongr
  have hray : ∀ m : ℕ, p.coefficient (n * m) (2 * (m : ℤ)) τ = 1 := by
    intro m
    induction m with
    | zero =>
      have h := hcoeff 0 0
      have hn0 : ¬ n ≤ 0 := not_le_of_gt hn
      simpa [hn0] using h
    | succ m ih =>
      have hle : n ≤ n * (m + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
      have hne00 : ¬(n * (m + 1) = 0 ∧ (2 * ((m + 1 : ℕ) : ℤ) = 0)) := by
        intro ⟨h0, _⟩
        exact Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hn) (Nat.succ_ne_zero m) h0
      have hsub : n * (m + 1) - n = n * m := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      have hsubk : (2 * ((m + 1 : ℕ) : ℤ)) - 2 = 2 * (m : ℤ) := by
        push_cast; ring
      have h2 := hcoeff (n * (m + 1)) (2 * ((m + 1 : ℕ) : ℤ))
      simp only [hle, ↓reduceIte, hne00, hsub, hsubk, ih] at h2
      exact sub_eq_zero.mp h2
  by_contra hne
  have hDne : (n : ℤ) + degA ≠ 0 := by
    intro h0
    apply hne
    omega
  letI : GradedAlgebra G :=
    { toDecomposition := p.isInternal.chooseDecomposition
      one_mem := p.one_mem
      mul_mem := fun {u v} _ _ hx hy => p.mul_mem u v ⟨_, hx⟩ ⟨_, hy⟩ }
  have hzero : ∀ (w : ℤ) (y : G w) (j : ℕ) (k : ℤ),
      w ≠ (j : ℤ) * 2 + k * degA → p.coefficient j k (y : K0) = 0 := by
    intro w y j k hw
    have h := p.coefficient_eq_zero j k w ((p.degreeEquiv w).symm y) hw
    rwa [LinearEquiv.apply_symm_apply] at h
  have hsum : ∀ (j : ℕ) (k : ℤ), p.coefficient j k τ =
      p.coefficient j k (((DirectSum.decompose G τ) ((j : ℤ) * 2 + k * degA)) : K0) := by
    intro j k
    have hg : (DirectSum.coeAddMonoidHom G) (DirectSum.decompose G τ) = τ :=
      (DirectSum.decompose G).left_inv τ
    conv_lhs => rw [← hg, ← DirectSum.sum_support_of (DirectSum.decompose G τ)]
    rw [map_sum, map_sum, Finset.sum_eq_single ((j : ℤ) * 2 + k * degA)]
    · rw [DirectSum.coeAddMonoidHom_of]
    · intro w _ hw
      rw [DirectSum.coeAddMonoidHom_of]
      exact hzero w _ j k hw
    · intro hnot
      simp only [DFinsupp.notMem_support_iff.mp hnot, DirectSum.coeAddMonoidHom_of,
        ZeroMemClass.coe_zero, map_zero]
  let degs : ℕ → ℤ := fun m => 2 * (m : ℤ) * ((n : ℤ) + degA)
  have hdeg_ray : ∀ (m : ℕ),
      ((n * m : ℕ) : ℤ) * 2 + (2 * (m : ℤ)) * degA = degs m := by
    intro m
    simp only [degs, Nat.cast_mul]
    ring
  have hcomp_ne : ∀ (m : ℕ), 0 < m → (DirectSum.decompose G τ) (degs m) ≠ 0 := by
    intro m hm
    have hr : p.coefficient (n * m) (2 * (m : ℤ))
        (((DirectSum.decompose G τ) (degs m)) : K0) = 1 := by
      have hr0 := hray m
      rw [hsum (n * m) (2 * (m : ℤ)), hdeg_ray m] at hr0
      exact hr0
    intro h0
    rw [h0, ZeroMemClass.coe_zero, map_zero] at hr
    exact zero_ne_one hr
  have hinj : Function.Injective degs := by
    intro m1 m2 h
    have hfactor : (2 : ℤ) * ((n : ℤ) + degA) ≠ 0 := mul_ne_zero (by norm_num) hDne
    have : (m1 : ℤ) = (m2 : ℤ) :=
      mul_left_cancel₀ hfactor (by simpa [degs, mul_assoc, mul_left_comm, mul_comm] using h)
    exact_mod_cast this
  let s := (DirectSum.decompose G τ).support
  have himg : Finset.image (fun m : ℕ => degs (m + 1)) (Finset.range (s.card + 1)) ⊆ s := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    exact DFinsupp.mem_support_iff.mpr (hcomp_ne (m + 1) (Nat.succ_pos m))
  have hcard := Finset.card_le_card himg
  have hinj' : Function.Injective fun m : ℕ => degs (m + 1) := fun a b h =>
    Nat.succ_injective (hinj h)
  rw [Finset.card_image_of_injective _ hinj', Finset.card_range] at hcard
  exact Nat.not_succ_le_self s.card hcard

/-- The geometric series `∑_m z^(n m) a^(2 m)` is a two-sided inverse of `1 - z^n a^2`
in a graded Laurent completion with `degA = -n < 0`; its coefficient of `z^j a^k` is `1`
when `j = n * m` and `k = 2 * m` for some natural `m`, and `0` otherwise. -/
theorem exists_one_sub_zpow_asq_inv {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (n : ℕ) (hn : (n : ℤ) = -degA) :
    ∃ τ : K0,
      τ * (1 - p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ n) * LaurentPolynomial.T 2)) =
          1 ∧
      (1 - p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ n) * LaurentPolynomial.T 2)) * τ =
          1 ∧
      (∀ (j : ℕ) (k : ℤ), (∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ)) →
        p.coefficient j k τ = 1) ∧
      (∀ (j : ℕ) (k : ℤ), (¬ ∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ)) →
        p.coefficient j k τ = 0) := by
  classical
  have hnpos : 0 < n := by
    have : degA ≠ 0 := ne_of_lt hdegA
    omega
  -- Geometric series coefficients on degree 0: 1 along the ray `(n m, 2 m)`.
  let coeff : ℕ → ℤ → ℂ := fun j k =>
    if ∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ) then 1 else 0
  have hcoeff_ray : ∀ m : ℕ, coeff (n * m) (2 * (m : ℤ)) = 1 := fun m =>
    if_pos ⟨m, rfl, rfl⟩
  have hcoeff_off : ∀ j k, (¬∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ)) → coeff j k = 0 :=
    fun j k h => if_neg h
  have hdeg : ∀ j k, coeff j k ≠ 0 → (j : ℤ) * 2 + k * degA = 0 := by
    intro j k hc
    dsimp [coeff] at hc
    split_ifs at hc with h
    · obtain ⟨m, rfl, rfl⟩ := h
      simp only [Nat.cast_mul, hn]
      ring
    · exact (hc rfl).elim
  obtain ⟨x, hx⟩ := exists_coefficient_eq_of_forall_finite p 0 coeff hdeg
    (fun m => finite_pairs_of_degree_eq hdegA 0 coeff hdeg m)
  set τ : K0 := (x : K0)
  set u : K0 :=
    p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ n) * LaurentPolynomial.T 2) with hu
  have hτcoeff : ∀ j k, p.coefficient j k τ = coeff j k := fun j k => hx j k
  have hgeom : ∀ j k,
      coeff j k - (if n ≤ j then coeff (j - n) (k - 2) else 0) =
        if j = 0 ∧ k = 0 then 1 else 0 := by
    intro j k
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      have hn0 : ¬ n ≤ 0 := not_le_of_gt hnpos
      simp only [hn0, ↓reduceIte, sub_zero]
      exact hcoeff_ray 0
    · by_cases hle : n ≤ j
      · simp only [hle, ↓reduceIte]
        by_cases hex : ∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ)
        · obtain ⟨m, rfl, rfl⟩ := hex
          have hm0 : m ≠ 0 := by
            intro hm
            subst hm
            exact hjk ⟨Nat.mul_zero n, by simp⟩
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hsub : n * (m' + 1) - n = n * m' := by
            rw [Nat.mul_succ, Nat.add_sub_cancel]
          have hsubk : (2 * ((m' + 1 : ℕ) : ℤ)) - 2 = 2 * (m' : ℤ) := by
            push_cast; ring
          rw [hcoeff_ray (m' + 1), hsub, hsubk, hcoeff_ray m', sub_self]
          simp only [hjk, ↓reduceIte]
        · have hprev_ne : ¬∃ m : ℕ, j - n = n * m ∧ k - 2 = 2 * (m : ℤ) := by
            intro ⟨m, hj', hk'⟩
            refine hex ⟨m + 1, ?_, ?_⟩
            · rw [← Nat.sub_add_cancel hle, hj', Nat.mul_succ]
            · have : k = 2 * (m : ℤ) + 2 := by linarith
              simp [this, Nat.cast_add, Nat.cast_one]
              ring
          rw [hcoeff_off j k hex, hcoeff_off (j - n) (k - 2) hprev_ne, sub_zero]
          simp only [hjk, ↓reduceIte]
      · simp only [hle, ↓reduceIte, sub_zero]
        have hex0 : ¬∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ) := by
          intro ⟨m, hj, hk⟩
          subst hj
          subst hk
          cases m with
          | zero => exact hjk ⟨Nat.mul_zero n, by simp⟩
          | succ m => exact hle (Nat.le_mul_of_pos_right n (Nat.succ_pos m))
        rw [hcoeff_off j k hex0]
        simp only [hjk, ↓reduceIte]
  have hprod_coeff : ∀ j k,
      p.coefficient j k (τ - τ * u) = if j = 0 ∧ k = 0 then 1 else 0 := by
    intro j k
    have hshift :
        p.coefficient j k (τ * u) =
          if n ≤ j then p.coefficient (j - n) (k - 2) τ else 0 := by
      rw [hu, mul_comm τ]
      exact coefficient_polynomialMap_monomial_mul_general hdegA p n 2 j k τ
    rw [map_sub, hshift]
    convert hgeom j k using 1
    · rw [hτcoeff]
      split_ifs with hle
      · rw [hτcoeff]
      · rfl
  have hdiff : τ - τ * u - 1 = 0 :=
    p.eq_zero_of_coefficient _ (fun j k => by
      rw [map_sub, hprod_coeff, laurentCoefficient_one, sub_self])
  have hleft : τ - τ * u = 1 := sub_eq_zero.mp hdiff
  have hmul : τ * (1 - u) = 1 := by
    convert hleft using 1
    rw [mul_sub, mul_one]
  have hτray : ∀ (j : ℕ) (k : ℤ), (∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ)) →
      p.coefficient j k τ = 1 := by
    rintro j k ⟨m, rfl, rfl⟩
    rw [hτcoeff, hcoeff_ray]
  have hτoff : ∀ (j : ℕ) (k : ℤ), (¬ ∃ m : ℕ, j = n * m ∧ k = 2 * (m : ℤ)) →
      p.coefficient j k τ = 0 := by
    intro j k h
    rw [hτcoeff, hcoeff_off j k h]
  refine ⟨τ, hmul, ?_, hτray, hτoff⟩
  rw [mul_comm]
  exact hmul

end HodgeAtoms
