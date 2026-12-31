module

public import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

namespace HodgeAtoms

/-- Let a ring be read by coefficients at the elements of an additive monoid, so that the support of
a product lies in the sum of the supports. If `Al` is a submonoid of allowed exponents and `V` is
superadditive and nonnegative on it, the elements with allowed support form a subring, and those
with allowed support where `V` is at least `n` form a decreasing multiplicative filtration of it by
two-sided ideals with intersection zero. -/
theorem exists_subring_ideal_filtration_of_support {R ι K : Type*} [Ring R] [AddCommMonoid ι]
    [AddCommGroup K] (c : ι → R →+ K) (hinj : ∀ x, (∀ i, c i x = 0) → x = 0)
    (hone : ∀ i, c i 1 ≠ 0 → i = 0)
    (hmul : ∀ x y i, c i (x * y) ≠ 0 → ∃ a b, a + b = i ∧ c a x ≠ 0 ∧ c b y ≠ 0)
    (Al : AddSubmonoid ι) (V : ι → ℝ) (hV0 : ∀ i ∈ Al, 0 ≤ V i)
    (hVadd : ∀ i ∈ Al, ∀ j ∈ Al, V i + V j ≤ V (i + j)) :
    ∃ (R' : Subring R) (I : ℕ → Ideal R'),
      (∀ x, x ∈ R' ↔ ∀ i, c i x ≠ 0 → i ∈ Al) ∧
      (∀ n (x : R'), x ∈ I n ↔ ∀ i, c i (x : R) ≠ 0 → (n : ℝ) ≤ V i) ∧
      (∀ n, (I n).IsTwoSided) ∧ Antitone I ∧ I 0 = ⊤ ∧
      (∀ m n, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n)) ∧
      ∀ x, (∀ n, x ∈ I n) → x = 0 := by
  classical
  let S : Set R := {x | ∀ i, c i x ≠ 0 → i ∈ Al}
  have hS_add : ∀ {x y : R}, x ∈ S → y ∈ S → x + y ∈ S := by
    intro x y hx hy i hi
    by_cases hxi : c i x = 0
    · by_cases hyi : c i y = 0
      · exact absurd (by simp [map_add, hxi, hyi]) hi
      · exact hy i hyi
    · exact hx i hxi
  let R' : Subring R :=
    { carrier := S
      zero_mem' := by
        intro i hi
        exact absurd (map_zero (c i)) hi
      one_mem' := by
        intro i hi
        have h := hone i hi
        rw [h]
        exact Al.zero_mem
      add_mem' := by
        intro x y hx hy
        exact hS_add hx hy
      mul_mem' := by
        intro x y hx hy i hi
        obtain ⟨a, b, hab, ha, hb⟩ := hmul x y i hi
        rw [← hab]
        exact Al.add_mem (hx a ha) (hy b hb)
      neg_mem' := by
        intro x hx i hi
        apply hx i
        simpa using hi }
  let I : ℕ → Ideal R' := fun n =>
    { carrier := {x : R' | ∀ i, c i (x : R) ≠ 0 → (n : ℝ) ≤ V i}
      zero_mem' := by
        intro i hi
        rw [Subring.coe_zero] at hi
        exact absurd (map_zero (c i)) hi
      add_mem' := by
        intro x y hx hy i hi
        rw [Subring.coe_add] at hi
        by_cases hxi : c i (x : R) = 0
        · by_cases hyi : c i (y : R) = 0
          · exact absurd (by simp [map_add, hxi, hyi]) hi
          · exact hy i hyi
        · exact hx i hxi
      smul_mem' := by
        intro a x hx i hi
        have hi' : c i ((a : R) * (x : R)) ≠ 0 := by
          simpa [Subring.coe_mul] using hi
        obtain ⟨p, q, hpq, hp, hq⟩ := hmul (a : R) (x : R) i hi'
        have hpAl : p ∈ Al := a.2 p hp
        have hVp : 0 ≤ V p := hV0 p hpAl
        have hxq : (n : ℝ) ≤ V q := hx q hq
        have hqAl : q ∈ Al := x.2 q hq
        have hsum : V p + V q ≤ V i := by
          rw [← hpq]
          exact hVadd p hpAl q hqAl
        linarith }
  refine ⟨R', I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro n x
    rfl
  · intro n
    constructor
    intro a b ha i hi
    have hi' : c i ((a : R) * (b : R)) ≠ 0 := by
      simpa [Subring.coe_mul] using hi
    obtain ⟨p, q, hpq, hp, hq⟩ := hmul (a : R) (b : R) i hi'
    have hpa : (n : ℝ) ≤ V p := ha p hp
    have hqAl : q ∈ Al := b.2 q hq
    have hVq : 0 ≤ V q := hV0 q hqAl
    have hsum : V p + V q ≤ V i := by
      rw [← hpq]
      exact hVadd p (a.2 p hp) q hqAl
    linarith
  · intro m n hmn x hx i hi
    have hnm : (n : ℝ) ≤ V i := hx i hi
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  · apply le_antisymm
    · intro x _; trivial
    · intro x _ i hi
      simpa using hV0 i (x.2 i hi)
  · intro m n x hx y hy i hi
    have hi' : c i ((x : R) * (y : R)) ≠ 0 := by
      simpa [Subring.coe_mul] using hi
    obtain ⟨a, b, hab, ha, hb⟩ := hmul (x : R) (y : R) i hi'
    have ha1 : (m : ℝ) ≤ V a := hx a ha
    have hb1 : (n : ℝ) ≤ V b := hy b hb
    have hAla : a ∈ Al := x.2 a ha
    have hAlb : b ∈ Al := y.2 b hb
    have hsum : V a + V b ≤ V i := by
      rw [← hab]
      exact hVadd a hAla b hAlb
    have hcast : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := Nat.cast_add m n
    rw [hcast]
    linarith
  · intro x hx
    have hx0 : (x : R) = 0 := by
      apply hinj
      intro i
      by_contra hci
      obtain ⟨n, hn⟩ := exists_nat_gt (V i)
      have hle : (n : ℝ) ≤ V i := hx n i hci
      linarith
    exact Subtype.ext hx0

end HodgeAtoms
