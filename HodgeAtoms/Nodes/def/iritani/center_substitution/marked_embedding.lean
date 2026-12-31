module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_kernel
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_monomial

public section

open scoped Classical

namespace HodgeAtoms

variable {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    {T : TwistData G} {T' : TwistData G'}

/-- Extend by zero along the inclusion of the unmarked exponents. -/
theorem exists_unmarked_hom (φ : G →+ G') (π : G' → G) (hπ : ∀ p, π (φ p) = p)
    (hK : ∀ p ∈ T.K, φ p ∈ T'.K)
    (hg : ∀ p ∈ T.K, T'.good (φ p) ↔ T.good p)
    (hs : ∀ p q, T'.sgn (φ p) (φ q) = T.sgn p q) :
    ∃ ι : TwistSeries T →+* TwistSeries T', ∀ f q,
      (ι f).coeff q = if φ (π q) = q then f.coeff (π q) else 0 := by
  let Φ := TwistKernel.monomial T T' φ (fun _ => 1) rfl (fun _ _ => (one_mul _).symm)
    (fun p hp _ => hK p hp) (fun p hp _ => hg p hp) (fun p q _ _ => hs p q)
    (fun q => {π q}) (fun p _ _ => Finset.mem_singleton.mpr (hπ p).symm)
  refine ⟨Φ.hom.toRingHom, fun f q => ?_⟩
  change (Φ.hom f).coeff q = _
  by_cases h : q ∈ T'.K ∧ T'.good q
  · rw [Φ.hom_coeff f h]
    simp only [Φ, TwistKernel.monomial_src, Finset.sum_singleton, TwistKernel.monomial_ker,
      ite_mul, one_mul, zero_mul]
  · rw [TwistSeries.coeff_eq_zero _ q h]
    split
    · next he =>
      exact (f.coeff_eq_zero _ fun hp => h (he ▸
        And.intro (hK _ hp.1) ((hg _ hp.1).mpr hp.2))).symm
    · rfl

/-- Multiplication by a power of an independent even marking monomial selects
exactly the corresponding marked coefficient of a series extended by zero. -/
theorem TwistSeries.coeff_unmarked_mul_pow (φ : G →+ G') (π : G' → G)
    (hπ : ∀ p, π (φ p) = p) (s : G')
    (hind : ∀ p q : G, ∀ m n : ℕ, φ p + m • s = φ q + n • s → p = q ∧ m = n)
    (hs : ∀ q, T'.sgn q s = 1) (hg : ∀ q, T'.good q → T'.good (q + s))
    (f : TwistSeries T) (F η : TwistSeries T') (c : ℂ)
    (hF : ∀ q, F.coeff q = if φ (π q) = q then f.coeff (π q) else 0)
    (hη : ∀ q, η.coeff q = if q = s then c else 0) (p : G) (m n : ℕ) :
    (F * η ^ m).coeff (φ p + n • s) = if m = n then f.coeff p * c ^ n else 0 := by
  have hp : F.coeff (φ p) = f.coeff p := by rw [hF, hπ, ite_eq_left rfl]
  have hm : ∀ q, (η ^ m).coeff q = if q = m • s then c ^ m else 0 := by
    intro q
    simpa only [one_mul, zero_add] using
      TwistSeries.coeff_mul_pow_of_single s hs hg 1 η 0 1 c
        (fun a => TwistSeries.coeff_one a) hη m q
  have hsg (k : ℕ) : T'.sgn (φ p) (k • s) = 1 := by
    induction k with
    | zero => rw [zero_nsmul, T'.sgn_zero_right]
    | succ k ih => rw [succ_nsmul, T'.sgn_add_right, ih, hs, one_mul]
  have hmem (a : TwistSeries T') (q : G') (h : a.coeff q ≠ 0) : q ∈ T'.K ∧ T'.good q :=
    Classical.byContradiction fun hq => h (a.coeff_eq_zero _ hq)
  have hpair (a b : G') (hab : a + b = φ p + n • s)
      (ha : F.coeff a ≠ 0) (hb : (η ^ m).coeff b ≠ 0) :
      (a, b) = (φ p, n • s) ∧ m = n := by
    have h1 : φ (π a) = a := by
      by_contra h
      exact ha ((hF a).trans (ite_eq_right h))
    have h2 : b = m • s := by
      by_contra h
      exact hb ((hm b).trans (ite_eq_right h))
    obtain ⟨he, hn⟩ := hind (π a) p m n (by rw [h1, ← h2, hab])
    exact ⟨Prod.ext (h1.symm.trans (congrArg φ he)) (by rw [h2, hn]), hn⟩
  by_cases h : φ p + n • s ∈ T'.K ∧ T'.good (φ p + n • s)
  · rw [TwistSeries.coeff_mul _ _ h, Finset.sum_eq_single (φ p, n • s)]
    · rw [hsg, one_mul, hp, hm]
      by_cases he : m = n
      · subst m
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : n • s ≠ m • s := fun e => he (hind p p m n (by rw [e])).2
        rw [ite_eq_right hne, mul_zero, ite_eq_right he]
    · intro x hx hne
      by_cases ha : F.coeff x.1 = 0
      · rw [ha, mul_zero, zero_mul]
      by_cases hb : (η ^ m).coeff x.2 = 0
      · rw [hb, mul_zero]
      exact (hne (hpair _ _ ((T'.mem_anti _ _).mp hx).2.2 ha hb).1).elim
    · intro hn
      by_cases ha : F.coeff (φ p) = 0
      · rw [ha, mul_zero, zero_mul]
      by_cases hb : (η ^ m).coeff (n • s) = 0
      · rw [hb, mul_zero]
      exact (hn ((T'.mem_anti _ _).mpr ⟨(hmem _ _ ha).1, (hmem _ _ hb).1, rfl⟩)).elim
  · rw [TwistSeries.coeff_eq_zero _ _ h]
    split
    · next he =>
      subst m
      rw [← hp, ← show (η ^ n).coeff (n • s) = c ^ n by rw [hm, ite_eq_left rfl]]
      by_cases ha : F.coeff (φ p) = 0
      · rw [ha, zero_mul]
      by_cases hb : (η ^ n).coeff (n • s) = 0
      · rw [hb, mul_zero]
      have hgood (k : ℕ) : T'.good (φ p + k • s) := by
        induction k with
        | zero => rw [zero_nsmul, add_zero]; exact (hmem _ _ ha).2
        | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hg _ ih
      exact (h ⟨T'.K.add_mem (hmem _ _ ha).1 (hmem _ _ hb).1, hgood n⟩).elim
    · rfl

end HodgeAtoms
