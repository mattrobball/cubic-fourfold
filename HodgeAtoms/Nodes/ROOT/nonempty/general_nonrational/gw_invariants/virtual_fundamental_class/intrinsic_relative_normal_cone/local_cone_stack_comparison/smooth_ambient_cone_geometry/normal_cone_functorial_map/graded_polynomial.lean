module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# Associated graded rings of polynomial rings

For an ideal `I` of `R`, the associated graded ring of the ideal `I + (X)` of `R[X]` is the
polynomial ring over `gr_I R` on the classes of the variables.
-/

public section

open MvPolynomial

universe u

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

variable {σ : Type*} {R : Type u} [CommRing R]

/-- A polynomial lies in the `n`-th power of the ideal `I + (X)` exactly when its coefficient of
`X ^ d` lies in `I ^ (n - deg d)` for every `d`. -/
theorem mem_sup_idealOfVars_pow_iff (I : Ideal R) (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ (I.map (C : R →+* MvPolynomial σ R) ⊔ idealOfVars σ R) ^ n ↔
      ∀ d : σ →₀ ℕ, p.coeff d ∈ I ^ (n - d.degree) := by
  classical
  set K : Ideal (MvPolynomial σ R) := I.map (C : R →+* MvPolynomial σ R) ⊔ idealOfVars σ R with hK
  have hK1 : ∀ q ∈ K, ∀ d : σ →₀ ℕ, q.coeff d ∈ I ^ (1 - d.degree) := by
    intro q hq d
    rcases Nat.eq_zero_or_pos d.degree with hd | hd
    · rw [hd, Nat.sub_zero, pow_one]
      rw [Finsupp.degree_eq_zero_iff] at hd
      subst hd
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hq
      rw [MvPolynomial.coeff_add]
      refine add_mem (MvPolynomial.mem_map_C_iff.mp ha 0) ?_
      have hb' : b ∈ idealOfVars σ R ^ 1 := by rwa [pow_one]
      rw [mem_pow_idealOfVars_iff] at hb'
      have : b.coeff 0 = 0 := by
        by_contra h
        have := hb' 0 (mem_support_iff.mpr h)
        simp at this
      rw [this]
      exact zero_mem _
    · rw [Nat.sub_eq_zero_of_le hd, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  constructor
  · induction n generalizing p with
    | zero =>
      intro _ d
      rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro hp d
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on
        (C := fun p => ∀ d : σ →₀ ℕ, p.coeff d ∈ I ^ (n + 1 - d.degree)) hp ?_ ?_ d
      · intro a ha b hb d
        rw [coeff_mul]
        refine Ideal.sum_mem _ fun x hx => ?_
        have hdeg : x.1.degree + x.2.degree = d.degree := by
          rw [← map_add, Finset.mem_antidiagonal.mp hx]
        have h1 := ih a ha x.1
        have h2 := hK1 b hb x.2
        have hmul := Ideal.mul_mem_mul h1 h2
        rw [← pow_add] at hmul
        exact Ideal.pow_le_pow_right (by omega) hmul
      · intro a b ha hb d
        rw [MvPolynomial.coeff_add]
        exact add_mem (ha d) (hb d)
  · intro h
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    have hC : (C (p.coeff d) : MvPolynomial σ R) ∈ K ^ (n - d.degree) := by
      have h1 : (I ^ (n - d.degree)).map (C : R →+* MvPolynomial σ R) ≤ K ^ (n - d.degree) := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono le_sup_left _
      exact h1 (Ideal.mem_map_of_mem _ (h d))
    have hX : (monomial d (1 : R) : MvPolynomial σ R) ∈ K ^ d.degree := by
      have h1 : (monomial d (1 : R) : MvPolynomial σ R) ∈ idealOfVars σ R ^ d.degree := by
        rw [mem_pow_idealOfVars_iff]
        intro x hx
        rw [Finset.mem_singleton.mp (support_monomial_subset hx)]
      exact Ideal.pow_right_mono le_sup_right _ h1
    have hmul := Ideal.mul_mem_mul hC hX
    rw [← pow_add, C_mul_monomial, mul_one] at hmul
    exact Ideal.pow_le_pow_right (by omega) hmul

/-- **The associated graded ring of `I + (X)` is a polynomial ring over `gr_I R`.** A ring map
`Φ : (gr_I R)[Y] → gr_{I + (X)} (R[X])` which is the graded map of the constants on coefficients
and sends each variable to the degree-one class of the corresponding variable is bijective. -/
theorem mvPolynomial_associatedGraded_bijective [Finite σ] (I : Ideal R)
    (K : Ideal (MvPolynomial σ R))
    (hK : K = I.map (C : R →+* MvPolynomial σ R) ⊔ idealOfVars σ R)
    (hIK : I ≤ K.comap (C : R →+* MvPolynomial σ R))
    (hX : ∀ i : σ, (X i : MvPolynomial σ R) ∈ K ^ 1)
    (Φ : MvPolynomial σ I.AssociatedGraded →+* K.AssociatedGraded)
    (hΦC : ∀ x, Φ (C x) = Ideal.AssociatedGraded.map (C : R →+* MvPolynomial σ R) hIK x)
    (hΦX : ∀ i, Φ (X i) = Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩) :
    Function.Bijective Φ := by
  classical
  have hmem : ∀ (n : ℕ) (p : MvPolynomial σ R),
      p ∈ K ^ n ↔ ∀ d : σ →₀ ℕ, p.coeff d ∈ I ^ (n - d.degree) := by
    intro n p
    rw [hK]
    exact mem_sup_idealOfVars_pow_iff I n p
  have hfin : ∀ n : ℕ, {d : σ →₀ ℕ | d.degree ≤ n}.Finite := fun n =>
    Finsupp.finite_of_degree_le n
  have hmono : ∀ (d : σ →₀ ℕ) (m : ℕ) (c : R), c ∈ I ^ m →
      (monomial d c : MvPolynomial σ R) ∈ K ^ (m + d.degree) := by
    intro d m c hc
    rw [hmem]
    intro e
    rw [coeff_monomial]
    split
    · subst e
      rwa [Nat.add_sub_cancel]
    · exact zero_mem _
  -- The image of a monomial.
  have hΦmono : ∀ (d : σ →₀ ℕ) (m : ℕ) (c : ↥(I ^ m)),
      Φ (monomial d (Ideal.AssociatedGraded.mk I m c)) =
        Ideal.AssociatedGraded.mk K (m + d.degree)
          ⟨monomial d (c : R), hmono d m c c.property⟩ := by
    have hbase : ∀ (m : ℕ) (c : ↥(I ^ m)),
        Φ (C (Ideal.AssociatedGraded.mk I m c)) =
          Ideal.AssociatedGraded.mk K m ⟨C (c : R), by
            have := hmono 0 m c c.property
            rwa [map_zero, add_zero] at this⟩ := by
      intro m c
      rw [hΦC, Ideal.AssociatedGraded.map_mk]
    have key : ∀ (d : σ →₀ ℕ) (m : ℕ) (c : ↥(I ^ m)),
        ∀ (k : ℕ) (hk : k = m + d.degree) (h : monomial d (c : R) ∈ K ^ k),
        Φ (monomial d (Ideal.AssociatedGraded.mk I m c)) =
          Ideal.AssociatedGraded.mk K k ⟨monomial d (c : R), h⟩ := by
      intro d
      induction d using Finsupp.induction with
      | zero =>
        intro m c k hk h
        rw [map_zero, add_zero] at hk
        subst hk
        rw [monomial_zero', hbase]
        rfl
      | single_add a b f _ _ ih =>
        intro m c k hk h
        have hstep : ∀ (j : ℕ) (e : σ →₀ ℕ) (l : ℕ) (hl : l = m + e.degree)
            (he : monomial e (c : R) ∈ K ^ l),
            Φ (monomial e (Ideal.AssociatedGraded.mk I m c)) =
              Ideal.AssociatedGraded.mk K l ⟨monomial e (c : R), he⟩ →
            ∀ (l' : ℕ) (hl' : l' = l + j)
              (he' : monomial (e + Finsupp.single a j) (c : R) ∈ K ^ l'),
            Φ (monomial (e + Finsupp.single a j) (Ideal.AssociatedGraded.mk I m c)) =
              Ideal.AssociatedGraded.mk K l' ⟨monomial (e + Finsupp.single a j) (c : R), he'⟩ := by
          intro j
          induction j with
          | zero =>
            intro e l hl he heq l' hl' he'
            rw [add_zero] at hl'
            subst hl'
            simp only [Finsupp.single_zero, add_zero] at he' ⊢
            exact heq
          | succ j ihj =>
            intro e l hl he heq l' hl' he'
            have hsplit : ∀ x : I.AssociatedGraded,
                (monomial (e + Finsupp.single a (j + 1)) x : MvPolynomial σ I.AssociatedGraded) =
                  monomial (e + Finsupp.single a j) x * X a := by
              intro x
              rw [Finsupp.single_add, ← add_assoc, monomial_add_single, pow_one]
            have hsplitR : (monomial (e + Finsupp.single a (j + 1)) (c : R) : MvPolynomial σ R) =
                  monomial (e + Finsupp.single a j) (c : R) * X a := by
              rw [Finsupp.single_add, ← add_assoc, monomial_add_single, pow_one]
            have hj : monomial (e + Finsupp.single a j) (c : R) ∈ K ^ (l + j) := by
              have := hmono (e + Finsupp.single a j) m c c.property
              rwa [map_add, Finsupp.degree_single, ← add_assoc, ← hl] at this
            rw [hsplit, map_mul, ihj e l hl he heq (l + j) rfl hj, hΦX,
              Ideal.AssociatedGraded.mk_mul_mk]
            have hl'' : l + j + 1 = l' := by omega
            subst hl''
            exact congrArg _ (Subtype.ext hsplitR.symm)
        have hf : monomial f (c : R) ∈ K ^ (m + f.degree) := hmono f m c c.property
        revert h
        rw [add_comm (Finsupp.single a b) f] at hk ⊢
        intro h
        refine hstep b f _ rfl hf (ih m c _ rfl hf) k ?_ h
        rw [hk, map_add, Finsupp.degree_single]
        omega
    intro d m c
    exact key d m c _ rfl _
  -- The inverse in degree `n`.
  let q : (n : ℕ) → ↥(K ^ n) → (σ →₀ ℕ) → I.AssociatedGraded := fun n p d =>
    Ideal.AssociatedGraded.mk I (n - d.degree) ⟨(p : MvPolynomial σ R).coeff d, (hmem n p).mp p.2 d⟩
  have hqadd : ∀ (n : ℕ) (p p' : ↥(K ^ n)) (d), q n (p + p') d = q n p d + q n p' d := by
    intro n p p' d
    simp only [q]
    rw [← map_add]
    exact congrArg _ (Subtype.ext (MvPolynomial.coeff_add _ _ _))
  let ρ : (n : ℕ) → ↥(K ^ n) →+ MvPolynomial σ I.AssociatedGraded := fun n =>
    { toFun := fun p => ∑ d ∈ (hfin n).toFinset, monomial d (q n p d)
      map_zero' := Finset.sum_eq_zero fun d _ => by
        have h0 : q n 0 d = 0 := by
          refine (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr ?_
          show (0 : MvPolynomial σ R).coeff d ∈ _
          rw [MvPolynomial.coeff_zero]
          exact zero_mem _
        rw [h0, map_zero]
      map_add' := fun p p' => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [hqadd, map_add] }
  have hρ0 : ∀ (n : ℕ) (p : ↥(K ^ n)), (p : MvPolynomial σ R) ∈ K ^ (n + 1) → ρ n p = 0 := by
    intro n p hp
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd' : d.degree ≤ n := (hfin n).mem_toFinset.mp hd
    have h0 : q n p d = 0 := by
      refine (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr ?_
      have h1 := (hmem (n + 1) _).mp hp d
      rwa [show n + 1 - d.degree = n - d.degree + 1 by omega] at h1
    rw [h0, map_zero]
  let τ : (n : ℕ) → K.GradedPiece n →+ MvPolynomial σ I.AssociatedGraded := fun n =>
    QuotientAddGroup.lift _ (ρ n) (fun p hp => by
      rw [AddMonoidHom.mem_ker]
      exact hρ0 n p hp)
  let Ψ : K.AssociatedGraded →+ MvPolynomial σ I.AssociatedGraded := DirectSum.toAddMonoid τ
  have hΨ : ∀ (n : ℕ) (p : ↥(K ^ n)), Ψ (Ideal.AssociatedGraded.mk K n p) = ρ n p := by
    intro n p
    rw [Ideal.AssociatedGraded.mk_apply]
    exact DirectSum.toAddMonoid_of τ n _
  have hleft : ∀ z, Ψ (Φ z) = z := by
    intro z
    induction z using MvPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial d x =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | of m g =>
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ g
        rw [← Ideal.AssociatedGraded.mk_apply, hΦmono, hΨ]
        show ∑ e ∈ (hfin (m + d.degree)).toFinset, monomial e (q _ _ e) = _
        rw [Finset.sum_eq_single d]
        · refine congrArg _ ?_
          simp only [q]
          rw [Ideal.AssociatedGraded.mk_congr (Nat.add_sub_cancel m d.degree)]
          refine congrArg _ (Subtype.ext ?_)
          show (monomial d (c : R)).coeff d = c
          rw [coeff_monomial, if_pos rfl]
        · intro e _ hne
          have : q (m + d.degree) ⟨monomial d (c : R), hmono d m c c.property⟩ e = 0 := by
            simp only [q]
            refine (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr ?_
            show (monomial d (c : R)).coeff e ∈ _
            rw [coeff_monomial, if_neg (Ne.symm hne)]
            exact zero_mem _
          rw [this, map_zero]
        · intro h
          refine absurd ((hfin _).mem_toFinset.mpr ?_) h
          exact Nat.le_add_left _ _
  refine ⟨Function.LeftInverse.injective hleft, fun y => ?_⟩
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨x', hx'⟩ := hb
    exact ⟨x + x', by rw [map_add, hx, hx']⟩
  | of n g =>
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    rw [← Ideal.AssociatedGraded.mk_apply]
    have key : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → R)
        (hf : ∀ d, monomial d (f d) ∈ K ^ n) (h : ∑ d ∈ s, monomial d (f d) ∈ K ^ n),
        ∃ x, Φ x = Ideal.AssociatedGraded.mk K n ⟨∑ d ∈ s, monomial d (f d), h⟩ := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty =>
        intro h
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (map_zero (Ideal.AssociatedGraded.mk K n)).symm
      | insert d s hd ih =>
        intro h
        have hs : ∑ e ∈ s, monomial e (f e) ∈ K ^ n := Ideal.sum_mem _ fun e _ => hf e
        obtain ⟨x, hx⟩ := ih hs
        obtain ⟨x', hx'⟩ : ∃ x', Φ x' = Ideal.AssociatedGraded.mk K n ⟨monomial d (f d), hf d⟩ := by
          have hfd : f d ∈ I ^ (n - d.degree) := by
            have := (hmem n _).mp (hf d) d
            rwa [coeff_monomial, if_pos rfl] at this
          by_cases hdeg : d.degree ≤ n
          · refine ⟨monomial d (Ideal.AssociatedGraded.mk I (n - d.degree) ⟨f d, hfd⟩), ?_⟩
            rw [hΦmono, Ideal.AssociatedGraded.mk_congr (Nat.sub_add_cancel hdeg)]
          · refine ⟨0, ?_⟩
            rw [map_zero, eq_comm, Ideal.AssociatedGraded.mk_eq_zero_iff]
            have h1 := hmono d 0 (f d) (by rw [pow_zero, Ideal.one_eq_top]; trivial)
            rw [zero_add] at h1
            exact Ideal.pow_le_pow_right (by omega) h1
        refine ⟨x' + x, ?_⟩
        rw [map_add, hx, hx', ← map_add]
        exact congrArg _ (Subtype.ext (Finset.sum_insert (f := fun e => monomial e (f e)) hd).symm)
    have hterm : ∀ d, monomial d ((p : MvPolynomial σ R).coeff d) ∈ K ^ n := by
      intro d
      have := hmono d (n - d.degree) _ ((hmem n p).mp p.2 d)
      exact Ideal.pow_le_pow_right (by omega) this
    have hsum := (p : MvPolynomial σ R).as_sum
    obtain ⟨x, hx⟩ := key _ _ hterm (hsum ▸ p.2)
    exact ⟨x, hx.trans (congrArg _ (Subtype.ext hsum.symm))⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
