module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

open Classical

public section

open Finset

namespace HodgeAtoms

/-- If a two-term recursion `N • a (i - 1) + α * a i` has only finitely many nonzero
entries, `α` is nilpotent and `a` vanishes above some bound, then `a` has finite support.
The factors need not sit in the center; everything sits on the left. -/
theorem finite_support_of_nilpotent_recursion {A : Type*} [Ring A] [Algebra ℂ A]
    (N : ℂ) (hN : N ≠ 0) (α : A) (hα : IsNilpotent α) (a : ℤ → A)
    (hb : ∃ B : ℤ, ∀ i, B < i → a i = 0)
    (h : (Function.support fun i => N • a (i - 1) + α * a i).Finite) :
    (Function.support a).Finite := by
  obtain ⟨B, hbB⟩ := hb
  obtain ⟨q, hq⟩ := hα
  by_cases hq0 : q = 0
  · subst hq0
    rw [pow_zero] at hq
    have ha : ∀ i, a i = 0 := fun i => by
      have h2 : a i = 1 * a i := (one_mul (a i)).symm
      rw [hq, zero_mul] at h2
      exact h2
    have hfin : Function.support a = ∅ := by
      ext i
      simp [Function.mem_support, ha]
    rw [hfin]
    exact Set.finite_empty
  · have hGmem : ∀ i : ℤ, i ∈ h.toFinset ↔ N • a (i - 1) + α * a i ≠ 0 := by
      intro i
      rw [Set.Finite.mem_toFinset]
      exact Function.mem_support
    have hGnot : ∀ i : ℤ, i ∉ h.toFinset → N • a (i - 1) + α * a i = 0 := by
      intro i hi
      rw [hGmem] at hi
      exact not_not.mp hi
    set H : Finset ℤ := insert (B + 1) h.toFinset with hH
    have hHne : H.Nonempty := ⟨B + 1, mem_insert_self _ _⟩
    set m : ℤ := H.min' hHne with hm
    have hmle : ∀ g : ℤ, g ∈ h.toFinset → m ≤ g := by
      intro g hg
      have hmem : g ∈ H := mem_insert_of_mem hg
      exact Finset.min'_le _ g hmem
    -- the three scalars
    set c : A := algebraMap ℂ A N with hc
    set cinv : A := algebraMap ℂ A N⁻¹ with hcinv
    have hmul : c * cinv = 1 := by
      rw [hc, hcinv, ← map_mul, mul_inv_cancel₀ hN, map_one]
    have hmul' : cinv * c = 1 := by
      rw [hc, hcinv, ← map_mul, inv_mul_cancel₀ hN, map_one]
    -- the key factor, shown nilpotent
    set δ : A := -(cinv * α) with hδ
    have hcomm2 : Commute cinv α := Algebra.commutes N⁻¹ α
    have hγα : (cinv * α) ^ q = 0 := by
      rw [hcomm2.mul_pow q, hq, mul_zero]
    have hδq : δ ^ q = 0 := by
      have hcomm3 : Commute (-1 : A) (cinv * α) := by
        have e : (-1 : A) * (cinv * α) = (cinv * α) * -1 := by
          rw [neg_one_mul, mul_neg_one]
        exact e
      rw [hδ, neg_eq_neg_one_mul, hcomm3.mul_pow q, hγα, mul_zero]
    -- the descending recursion
    have aux : ∀ k : ℕ, k ≤ q → ∀ i : ℤ, (∀ l : ℕ, l < k → i - (l : ℤ) ∉ h.toFinset) →
        a (i - (k : ℤ)) = δ ^ k * a i := by
      intro k
      induction k with
      | zero =>
        intro _ i _
        rw [Nat.cast_zero, sub_zero, pow_zero, one_mul]
      | succ k ihk =>
        intro hkq i hi
        have hk : k ≤ q := Nat.le_of_succ_le hkq
        -- `a (i-1) = δ * a i`, from the index `i` itself
        have h1 : a (i - 1) = δ * a i := by
          have hi0 : i ∉ h.toFinset := by
            have hi0' := hi 0 (Nat.zero_lt_succ k)
            rwa [Nat.cast_zero, sub_zero] at hi0'
          have heq : N • a (i - 1) + α * a i = 0 := hGnot i hi0
          rw [Algebra.smul_def] at heq
          have hc_a : c * a (i - 1) = -(α * a i) := by
            rw [hc]
            exact add_eq_zero_iff_eq_neg.mp heq
          calc a (i - 1) = cinv * (c * a (i - 1)) := by
                rw [← mul_assoc, hmul', one_mul]
            _ = cinv * (-(α * a i)) := by rw [hc_a]
            _ = δ * a i := by rw [hδ, mul_neg, ← mul_assoc, ← neg_mul]
        -- apply the induction hypothesis one step down
        have hst : (i - 1) - (k : ℤ) = i - ((k + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        have h2 : a ((i - 1) - (k : ℤ)) = δ ^ k * a (i - 1) :=
          ihk hk (i - 1) (fun l hl => by
            have hcn := hi (l + 1) (by omega)
            have hcast : (i - 1) - (l : ℤ) = i - ((l + 1 : ℕ) : ℤ) := by
              push_cast
              ring
            rwa [hcast])
        rw [hst] at h2
        rw [h1, ← mul_assoc] at h2
        rw [pow_succ]
        exact h2
    -- lower bound outside `G`
    have hlow : ∀ j : ℤ, j < m - (q : ℤ) → a j = 0 := by
      intro j hj
      have hge : ∀ l : ℕ, l < q → j + (q : ℤ) - (l : ℤ) ∉ h.toFinset := by
        intro l hl hg
        have hg2 := hmle _ hg
        omega
      have hq_eq : j + (q : ℤ) - (q : ℤ) = j := by omega
      have ha := aux q (le_refl q) (j + (q : ℤ)) hge
      rw [hq_eq, hδq, zero_mul] at ha
      exact ha
    -- everything is supported in `Icc (m - q) B`
    apply Set.Finite.subset (Finset.Icc (m - (q : ℤ)) B).finite_toSet
    intro j hj
    rw [Function.mem_support] at hj
    have hle : j ≤ B := by
      by_contra hcon
      rw [not_le] at hcon
      exact hj (hbB j hcon)
    have hge : m - (q : ℤ) ≤ j := by
      by_contra hcon
      rw [not_le] at hcon
      exact hj (hlow j hcon)
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hge, hle⟩)

/-- If `d = 0` satisfies `n d = 0` and every antidiagonal summand with `p.2 ≠ 0`
drops `rank` and keeps `n` at zero, then any positive-`n` direction that kills `κ`
powers shows `V d` has finite support on the classes with `n d = 0`. -/
theorem zero_degree_finite_support {Γ H A : Type*} [AddCommMonoid Γ] [Finset.HasAntidiagonal Γ]
    [Ring H] [Ring A] [Algebra ℂ A] (rank : Γ → ℕ)
    (hrank : ∀ d, ∀ p ∈ Finset.antidiagonal d, p.2 ≠ 0 → rank p.1 < rank d)
    (n : Γ → ℕ) (hn : ∀ d, ∀ p ∈ Finset.antidiagonal d, n p.1 + n p.2 = n d)
    (lam κ : H) (lamA : A) (hreg : ∀ x : A, lamA * x = 0 → x = 0)
    (V : Γ → H →+ (ℤ → A)) (M : Γ → H → H)
    (hb : ∀ d y, ∃ B : ℤ, ∀ i, B < i → V d y i = 0)
    (hzero : ∀ y, (Function.support (V 0 y)).Finite)
    (hlam : ∀ d y i, V d (lam * y) i = lamA * V d y i)
    (hκ : ∀ d, d ≠ 0 → n d = 0 → ∀ y i, V d (lam * y) i = V d (κ * y) i)
    (hdir : ∀ d, d ≠ 0 → n d = 0 → ∃ (ξ : H) (c : Γ → ℂ) (α : A) (q : ℕ),
      c d ≠ 0 ∧ IsNilpotent α ∧ ξ ^ q * κ = 0 ∧
      ∀ y i, c d • V d y (i - 1) + α * V d y i - V d (ξ * y) i =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0), c p.2 • V p.1 (M p.2 y) i) :
    ∀ d, n d = 0 → ∀ y, (Function.support (V d y)).Finite := by
  have hInd : ∀ k, ∀ d, rank d = k → n d = 0 → ∀ y, (Function.support (V d y)).Finite :=
    fun k => Nat.strong_induction_on k (fun k ih d hr hn0 y => by
      by_cases hd0 : d = 0
      · subst hd0
        exact hzero y
      · obtain ⟨ξ, c, α, q, hd0c, hnil, hξκ, heq⟩ := hdir d hd0 hn0
        -- descending induction on `q - j`: `V d (ξ^(q-j) • ...)` has finite support
        have descend : ∀ j : ℕ, j ≤ q →
            (Function.support (V d (ξ ^ (q - j) * (κ * y)))).Finite := by
          intro j
          induction j with
          | zero =>
            intro _
            have hξy : ξ ^ q * (κ * y) = 0 := by
              rw [← mul_assoc, hξκ, zero_mul]
            rw [Nat.sub_zero, hξy]
            have hV0 : V d 0 = (0 : ℤ → A) := map_zero (V d)
            rw [hV0]
            have hz : Function.support (0 : ℤ → A) = ∅ := by
              ext i
              simp
            rw [hz]
            exact Set.finite_empty
          | succ j ihj =>
            intro hjq
            have hjq' : j ≤ q := Nat.le_of_succ_le hjq
            set y' : H := ξ ^ (q - (j + 1)) * (κ * y) with hy'
            have hξy' : ξ * y' = ξ ^ (q - j) * (κ * y) := by
              rw [hy', ← mul_assoc, ← pow_succ']
              congr 2
              omega
            have hfinNext : (Function.support (V d (ξ * y'))).Finite := by
              rw [hξy']
              exact ihj hjq'
            -- the right-hand sum has finite support
            have hfinP : ∀ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                (Function.support (V p.1 (M p.2 y'))).Finite := by
              intro p hp
              rw [Finset.mem_filter] at hp
              obtain ⟨hpd, hp2⟩ := hp
              have hnn := hn d p hpd
              have hn1 : n p.1 = 0 := by omega
              have hlt : rank p.1 < k := by
                have h2 := hrank d p hpd hp2
                omega
              exact ih (rank p.1) hlt p.1 rfl hn1 (M p.2 y')
            have hR : (Function.support fun i =>
                ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                  c p.2 • V p.1 (M p.2 y') i).Finite := by
              have hsubset : (Function.support fun i =>
                  ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                    c p.2 • V p.1 (M p.2 y') i) ⊆
                  ⋃ p ∈ ((Finset.antidiagonal d).filter (fun p => p.2 ≠ 0) : Set (Γ × Γ)),
                    Function.support (V p.1 (M p.2 y')) := by
                intro i hi
                rw [Function.mem_support] at hi
                by_contra hcon
                have hz : ∀ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                    c p.2 • V p.1 (M p.2 y') i = 0 := by
                  intro p hp
                  have h3 : i ∉ Function.support (V p.1 (M p.2 y')) := by
                    intro hmem
                    exact hcon (Set.mem_iUnion.mpr
                      ⟨p, Set.mem_iUnion.mpr ⟨Finset.mem_coe.mpr hp, hmem⟩⟩)
                  rw [Function.mem_support, not_not] at h3
                  rw [h3, smul_zero]
                exact hi (Finset.sum_eq_zero hz)
              exact Set.Finite.subset
                (Set.Finite.biUnion (Finset.finite_toSet _)
                  (fun p hp => hfinP p (Finset.mem_coe.mp hp))) hsubset
            -- the two sides agree as functions
            have hsum : (fun i => c d • V d y' (i - 1) + α * V d y' i)
                = fun i =>
                  (∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                    c p.2 • V p.1 (M p.2 y') i) + V d (ξ * y') i := by
              funext i
              have hi := heq y' i
              rw [← hi]
              exact (sub_add_cancel _ _).symm
            have hfinTotal : (Function.support fun i =>
                (∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                  c p.2 • V p.1 (M p.2 y') i) + V d (ξ * y') i).Finite :=
              (hR.union hfinNext).subset (Function.support_add _ _)
            rw [← hsum] at hfinTotal
            exact finite_support_of_nilpotent_recursion (c d) hd0c α hnil
              (fun i => V d y' i) (hb d y') hfinTotal
        have hfinκ : (Function.support (V d (κ * y))).Finite := by
          have hq := descend q (le_refl q)
          rw [Nat.sub_self, pow_zero, one_mul] at hq
          exact hq
        have hfinLam : (Function.support (V d (lam * y))).Finite := by
          have hfun : V d (lam * y) = V d (κ * y) := funext fun i => hκ d hd0 hn0 y i
          rw [hfun]
          exact hfinκ
        have hfinLamA : (Function.support fun i => lamA * V d y i).Finite := by
          have hfun : V d (lam * y) = fun i => lamA * V d y i := funext fun i => hlam d y i
          rw [← hfun]
          exact hfinLam
        exact Set.Finite.subset hfinLamA (by
          intro i hi
          rw [Function.mem_support] at hi ⊢
          intro hlamA0
          exact hi (hreg (V d y i) hlamA0)))
  exact fun d hn0 y => hInd (rank d) d rfl hn0 y

/-- Level `n d` pole induction: if the degree-against-`η` index `n` splits
`antidiagonals`, `η` squares to `λ * η`, the fundamental solution satisfies the
Novikov recursion, classes with `n = 0` have finite support, and `P` is built from
finite-support, mono, add, smul, shift and one division by `(k+1) • · - λ • ·`,
then `V d` satisfies `P (n d)`. -/
theorem pole_level_induction {Γ H A : Type*} [AddCommMonoid Γ] [Finset.HasAntidiagonal Γ]
    [Ring H] [Ring A] [Algebra ℂ A]
    (n : Γ → ℕ) (hn : ∀ d, ∀ p ∈ Finset.antidiagonal d, n p.1 + n p.2 = n d)
    (lam η : H) (hη : η * η = lam * η) (lamA : A)
    (V : Γ → H →+ (ℤ → A)) (M : Γ → H → H)
    (hb : ∀ d y, ∃ B : ℤ, ∀ i, B < i → V d y i = 0)
    (hlam : ∀ d y i, V d (lam * y) i = lamA * V d y i)
    (hQ : ∀ d, d ≠ 0 → ∀ y i, (n d : ℂ) • V d y (i - 1) - V d (η * y) i =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
          (n p.2 : ℂ) • V p.1 (M p.2 y) i)
    (hn0 : n 0 = 0)
    (h0 : ∀ d, n d = 0 → ∀ y, (Function.support (V d y)).Finite)
    (P : ℕ → (ℤ → A) → Prop)
    (Pfin : ∀ a, (Function.support a).Finite → P 0 a)
    (Pmono : ∀ k l a, k ≤ l → P k a → P l a)
    (Padd : ∀ k a b, P k a → P k b → P k (a + b))
    (Psmul : ∀ k (c : ℂ) a, P k a → P k (c • a))
    (Pshift : ∀ k a, P k a → P k (fun i => a (i + 1)))
    (Pdiv : ∀ (k : ℕ) a, (∃ B : ℤ, ∀ i, B < i → a i = 0) →
      P k (fun i => ((k + 1 : ℕ) : ℂ) • a (i - 1) - lamA * a i) → P (k + 1) a) :
    ∀ d y, P (n d) (V d y) := by
  have hzfin : (Function.support (0 : ℤ → A)).Finite := by
    have hz : Function.support (0 : ℤ → A) = ∅ := by
      ext i
      simp
    rw [hz]
    exact Set.finite_empty
  have hInd : ∀ k, ∀ d, n d = k → ∀ y, P k (V d y) :=
    fun k => Nat.strong_induction_on k (fun k ih d hnk y => by
      by_cases hk0 : k = 0
      · subst hk0
        exact Pfin _ (h0 d hnk y)
      · obtain ⟨l, hkl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        subst hkl
        have hd0 : d ≠ 0 := by
          rintro rfl
          rw [hn0] at hnk
          omega
        have hnd : (n d : ℂ) = ((l + 1 : ℕ) : ℂ) := by rw [hnk]
        -- each antidiagonal term is `P l` at any `y'`
        have hterm : ∀ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0), ∀ y',
            P l (fun i => (n p.2 : ℂ) • V p.1 (M p.2 y') i) := by
          intro p hp y'
          rw [Finset.mem_filter] at hp
          obtain ⟨hpd, hp2⟩ := hp
          have hnn := hn d p hpd
          rw [hnk] at hnn
          rcases Nat.eq_zero_or_pos (n p.2) with hp0 | hp20
          · have hz2 : (Function.support fun i => (n p.2 : ℂ) • V p.1 (M p.2 y') i).Finite := by
              rw [hp0]
              have hz0 : (fun i => ((0 : ℕ) : ℂ) • V p.1 (M p.2 y') i) = 0 := by
                funext i
                simp
              rw [hz0]
              exact hzfin
            exact Pmono 0 l _ (Nat.zero_le _) (Pfin _ hz2)
          · have hnp1 : n p.1 ≤ l := by omega
            exact Psmul l ((n p.2 : ℕ) : ℂ) (V p.1 (M p.2 y'))
              (Pmono (n p.1) l _ hnp1 (ih (n p.1) (by omega) p.1 rfl (M p.2 y')))
        -- finite sums of `P l`-terms stay `P l`
        have hsum_ind : ∀ (t : Finset (Γ × Γ)),
            (∀ p ∈ t, ∀ y', P l (fun i => (n p.2 : ℂ) • V p.1 (M p.2 y') i)) →
            ∀ y', P l (fun i => ∑ p ∈ t, (n p.2 : ℂ) • V p.1 (M p.2 y') i) := by
          intro t
          induction t using Finset.induction with
          | empty =>
            intro ht y'
            have hf0 : (fun i => ∑ p ∈ (∅ : Finset (Γ × Γ)),
                (n p.2 : ℂ) • V p.1 (M p.2 y') i) = 0 := by
              funext i
              exact Finset.sum_empty
            rw [hf0]
            exact Pmono 0 l _ (Nat.zero_le _) (Pfin _ hzfin)
          | insert p t hpt iht =>
            intro ht y'
            have hf : (fun i => ∑ q ∈ insert p t, (n q.2 : ℂ) • V q.1 (M q.2 y') i)
                = (fun i => (n p.2 : ℂ) • V p.1 (M p.2 y') i)
                  + (fun i => ∑ q ∈ t, (n q.2 : ℂ) • V q.1 (M q.2 y') i) := by
              funext i
              rw [Finset.sum_insert hpt, Pi.add_apply]
            rw [hf]
            exact Padd l _ _ (ht p (Finset.mem_insert_self p t) y')
              (iht (fun q hq y'' => ht q (Finset.mem_insert_of_mem hq) y'') y')
        have hR : ∀ y', P l (fun i => ∑ p ∈
            (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
              (n p.2 : ℂ) • V p.1 (M p.2 y') i) :=
          fun y' => hsum_ind _ hterm y'
        -- step (ii): `P (l+1)` for `V d (η * y)` via one division
        have hη2 : η * (η * y) = lam * (η * y) := by
          calc η * (η * y) = (η * η) * y := by rw [mul_assoc]
            _ = (lam * η) * y := by rw [hη]
            _ = lam * (η * y) := by rw [mul_assoc]
        have hQη : ∀ i, (n d : ℂ) • V d (η * y) (i - 1) - lamA * V d (η * y) i =
            ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
              (n p.2 : ℂ) • V p.1 (M p.2 (η * y)) i := by
          intro i
          have hi := hQ d hd0 (η * y) i
          rw [hη2, hlam d (η * y) i] at hi
          exact hi
        have hPη : P (l + 1) (V d (η * y)) := by
          refine Pdiv l (V d (η * y)) (hb d (η * y)) ?_
          rw [show (fun i => ((l + 1 : ℕ) : ℂ) • (V d (η * y)) (i - 1)
                - lamA * (V d (η * y)) i)
              = (fun i => ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                  (n p.2 : ℂ) • V p.1 (M p.2 (η * y)) i) from
            funext fun i => by rw [← hnd]; exact hQη i]
          exact hR (η * y)
        -- step (iii): transport back along `y`
        have hQyi : ∀ i : ℤ, ((l + 1 : ℕ) : ℂ) • V d y i =
            V d (η * y) (i + 1) + ∑ p ∈
              (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
                (n p.2 : ℂ) • V p.1 (M p.2 y) (i + 1) := by
          intro i
          have hi := hQ d hd0 y (i + 1)
          rw [hnd] at hi
          have hshift : i + 1 - 1 = i := by omega
          rw [hshift] at hi
          rw [← hi]
          exact ((add_comm _ _).trans (sub_add_cancel _ _)).symm
        have hfshift : P (l + 1) (fun i => V d (η * y) (i + 1)) :=
          Pshift (l + 1) (V d (η * y)) hPη
        have hRshift : P (l + 1) (fun i => ∑ p ∈
            (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
              (n p.2 : ℂ) • V p.1 (M p.2 y) (i + 1)) :=
          Pmono l (l + 1) _ (Nat.le_succ l) (Pshift l _ (hR y))
        have hne : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
        have hsumadd : P (l + 1)
            ((fun i => V d (η * y) (i + 1)) +
             (fun i => ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
               (n p.2 : ℂ) • V p.1 (M p.2 y) (i + 1))) :=
          Padd (l + 1) _ _ hfshift hRshift
        have hY : V d y = ((l + 1 : ℕ) : ℂ)⁻¹ •
            ((fun i => V d (η * y) (i + 1)) +
             (fun i => ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.2 ≠ 0),
               (n p.2 : ℂ) • V p.1 (M p.2 y) (i + 1))) := by
          funext i
          rw [Pi.smul_apply, Pi.add_apply, ← hQyi i]
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hY]
        exact Psmul (l + 1) _ _ hsumadd)
  exact fun d y => hInd (n d) d rfl y

end HodgeAtoms
