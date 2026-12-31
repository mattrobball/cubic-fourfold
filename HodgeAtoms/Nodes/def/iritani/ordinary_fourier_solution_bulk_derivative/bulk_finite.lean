module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_ring
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- A nonzero coefficient of a product comes from nonzero coefficients of the factors. -/
theorem TwistSeries.exists_of_coeff_mul_ne_zero {G : Type*} [AddCommMonoid G] {T : TwistData G}
    (f g : TwistSeries T) (s : G) (h : (f * g).coeff s ≠ 0) :
    ∃ p ∈ T.anti s, f.coeff p.1 ≠ 0 ∧ g.coeff p.2 ≠ 0 := by
  have hs : s ∈ T.K ∧ T.good s := by
    by_contra hs
    exact h ((f * g).coeff_eq_zero s hs)
  rw [TwistSeries.coeff_mul _ _ hs] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p, hp, fun h0 => hne ?_, fun h0 => hne ?_⟩
  · rw [h0, mul_zero, zero_mul]
  · rw [h0, mul_zero]

/-- A pointwise finite sum of series may be multiplied term by term. -/
theorem TwistSeries.coeff_mul_of_finsum {G W : Type*} [AddCommMonoid G] {T : TwistData G}
    (Z g : TwistSeries T) (a : W → ℂ) (f : W → TwistSeries T)
    (hfin : ∀ s, (Function.support fun w => (f w).coeff s).Finite)
    (hZ : ∀ s, Z.coeff s = ∑ᶠ w, a w * (f w).coeff s) (s : G) :
    (Z * g).coeff s = ∑ᶠ w, a w * (f w * g).coeff s := by
  by_cases hs : s ∈ T.K ∧ T.good s
  swap
  · rw [(Z * g).coeff_eq_zero s hs]
    refine (finsum_congr fun w => ?_).trans finsum_zero |>.symm
    rw [(f w * g).coeff_eq_zero s hs, mul_zero]
  have hfin' : ∀ p : G × G, (Function.support fun w =>
      a w * (T.sgn p.1 p.2 * (f w).coeff p.1 * g.coeff p.2)).Finite := fun p =>
    (hfin p.1).subset fun w hw h0 => hw (by
      dsimp only
      rw [show (f w).coeff p.1 = 0 from h0, mul_zero, zero_mul, mul_zero])
  have h1 : ∀ w, a w * (f w * g).coeff s =
      ∑ p ∈ T.anti s, a w * (T.sgn p.1 p.2 * (f w).coeff p.1 * g.coeff p.2) := fun w => by
    rw [TwistSeries.coeff_mul _ _ hs, Finset.mul_sum]
  rw [finsum_congr h1, finsum_sum_comm _ _ fun p _ => hfin' p, TwistSeries.coeff_mul _ _ hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hZ, show T.sgn p.1 p.2 * (∑ᶠ w, a w * (f w).coeff p.1) * g.coeff p.2 =
    (T.sgn p.1 p.2 * g.coeff p.2) * ∑ᶠ w, a w * (f w).coeff p.1 by ring, mul_finsum]
  refine finsum_congr fun w => ?_
  ring

section

variable {L J I D : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c : J →₀ ℕ)

theorem bulkTwist_mem_total (s : (L × ℕ) × (J →₀ ℕ)) :
    s ∈ (bulkTwist θ A hA c).K ↔ bulkTotal c s ∈ A := by
  rw [bulkTwist_mem_K, bulkTotal_apply]

/-- A nonzero coefficient of a product of families without constant term comes from a
decomposition into as many nonzero elements of `A` as there are factors. -/
theorem bulkWord_exists_list (x : I → L × (J →₀ ℕ) → ℂ) (hx0 : ∀ i, x i 0 = 0) :
    ∀ (w : List I) (s : (L × ℕ) × (J →₀ ℕ)),
      (w.map fun i => bulkLift θ A hA c 0 (x i)).prod.coeff s ≠ 0 →
      ∃ fs : List (L × (J →₀ ℕ)), fs.length = w.length ∧ (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧
        fs.sum = bulkTotal c s := by
  intro w
  induction w with
  | nil =>
    intro s hs
    refine ⟨[], rfl, fun y hy => absurd hy List.not_mem_nil, ?_⟩
    rw [List.map_nil, List.prod_nil, TwistSeries.coeff_one] at hs
    have h0 : s = 0 := by
      by_contra h0
      exact hs (if_neg h0)
    rw [h0, map_zero, List.sum_nil]
  | cons i w ih =>
    intro s hs
    rw [List.map_cons, List.prod_cons] at hs
    obtain ⟨p, hp, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ s hs
    obtain ⟨hK1, -, h3⟩ := ((bulkTwist θ A hA c).mem_anti _ _).mp hp
    obtain ⟨fs, hl, hfs, hsum⟩ := ih p.2 h2
    rw [bulkLift_coeff] at h1
    have h4 : p.1.1.2 = 0 := by
      by_contra h4
      exact h1 (if_neg fun h => h4 h.1)
    have h5 : x i (p.1.1.1, p.1.2) ≠ 0 := by
      intro h5
      rw [h5, ite_self] at h1
      exact h1 rfl
    have h6 : bulkTotal c p.1 = (p.1.1.1, p.1.2) := by
      rw [bulkTotal_apply, h4, zero_smul, add_zero]
    refine ⟨bulkTotal c p.1 :: fs, by rw [List.length_cons, List.length_cons, hl], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨(bulkTwist_mem_total θ A hA c p.1).mp hK1, fun h0 => h5 ?_⟩
        rw [← h6, h0, hx0]
      · exact hfs y hy
    · rw [List.sum_cons, hsum, ← map_add, h3]

/-- Only finitely many monomials have a nonzero coefficient at a given element. -/
theorem bulkMonomial_finite [Finite I] (x : I → L × (J →₀ ℕ) → ℂ) (hx0 : ∀ i, x i 0 = 0)
    (s : (L × ℕ) × (J →₀ ℕ)) :
    {P : I →₀ ℕ |
      (superMonomial (fun i => bulkLift θ A hA c 0 (x i)) P).coeff s ≠ 0}.Finite := by
  by_cases hs : bulkTotal c s ∈ A
  swap
  · refine Set.finite_empty.subset fun P hP => hP ?_
    exact TwistSeries.coeff_eq_zero _ s fun h => hs ((bulkTwist_mem_total θ A hA c s).mp h.1)
  obtain ⟨n, hn⟩ := ((hA _ hs).image List.length).bddAbove
  have hlists : {l : List I | l.length ≤ n}.Finite := List.finite_length_le I n
  refine (hlists.image fun l : List I => Multiset.toFinsupp (l : Multiset I)).subset fun P hP => ?_
  refine ⟨P.toMultiset.sort (· ≤ ·), ?_, ?_⟩
  · obtain ⟨fs, hl, hfs, hsum⟩ := bulkWord_exists_list θ A hA c x hx0 _ s (by
      have h := hP
      rw [Set.mem_ofPred_eq, superMonomial_def] at h
      exact h)
    show (P.toMultiset.sort (· ≤ ·)).length ≤ n
    rw [← hl]
    exact hn ⟨fs, ⟨hfs, hsum⟩, rfl⟩
  · show Multiset.toFinsupp ((P.toMultiset.sort (· ≤ ·) : List I) : Multiset I) = P
    rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

/-- The series of one curve class: its character at its exponent. -/
def bulkClass [Zero D] (e : D → L) (χ : D → ℂ) (d : D) : TwistSeries (bulkTwist θ A hA c) :=
  bulkLift θ A hA c 0 fun x => if x = (e d, 0) then χ d else 0

variable (e : D → L) (χ : D → ℂ)

theorem bulkClass_coeff_ne_zero [Zero D] (d : D) (s : (L × ℕ) × (J →₀ ℕ))
    (h : (bulkClass θ A hA c e χ d).coeff s ≠ 0) : s = ((e d, 0), 0) := by
  unfold bulkClass at h
  rw [bulkLift_coeff] at h
  have h1 : s.1.2 = 0 := by
    by_contra h1
    exact h (if_neg fun h' => h1 h'.1)
  have h2 : (s.1.1, s.2) = (e d, 0) := by
    by_contra h2
    rw [if_neg h2, ite_self] at h
    exact h rfl
  obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h2
  exact Prod.ext (Prod.ext h3 h1) h4

theorem bulkClass_coeff_self [Zero D] (he : ∀ d, (e d, 0) ∈ A) (d : D) :
    (bulkClass θ A hA c e χ d).coeff ((e d, 0), 0) = χ d := by
  unfold bulkClass
  have hK : (((e d, 0), 0) : (L × ℕ) × (J →₀ ℕ)) ∈ (bulkTwist θ A hA c).K := by
    rw [bulkTwist_mem_K]
    show (e d, 0 + 0 • c) ∈ A
    rw [zero_smul, add_zero]
    exact he d
  have hg : (bulkTwist θ A hA c).good ((e d, 0), 0) :=
    (bulkTwist_good θ A hA c _).mpr fun j _ => Nat.zero_le _
  rw [bulkLift_coeff]
  exact (if_pos ⟨rfl, hK, hg⟩).trans (if_pos rfl)

/-- The class series commute with every series. -/
theorem bulkClass_mul_comm [Zero D] (d : D) (f : TwistSeries (bulkTwist θ A hA c)) :
    f * bulkClass θ A hA c e χ d = bulkClass θ A hA c e χ d * f := by
  refine (TwistSeries.mul_eq_smul_mul f _ 1 fun p q _ hq _ => ?_).trans (one_smul _ _)
  rw [bulkClass_coeff_ne_zero θ A hA c e χ d q hq, one_mul, bulkTwist_sgn, bulkTwist_sgn]
  have h1 := (bulkTwist θ A hA c).sgn_zero_left p
  have h2 := (bulkTwist θ A hA c).sgn_zero_right p
  rw [bulkTwist_sgn] at h1 h2
  exact h2.trans h1.symm

/-- Multiplication by a class series shifts the exponent by the exponent of the class. -/
theorem bulkClass_mul_coeff [Zero D] (he : ∀ d, (e d, 0) ∈ A) (d : D)
    (f : TwistSeries (bulkTwist θ A hA c)) (l : L) (n : ℕ) (m : J →₀ ℕ)
    (hs : ((l, n), m) ∈ (bulkTwist θ A hA c).K ∧ (bulkTwist θ A hA c).good ((l, n), m)) :
    (bulkClass θ A hA c e χ d * f).coeff ((l, n), m) = χ d * f.coeff ((l - e d, n), m) := by
  have hsum : (((e d, 0), 0) : (L × ℕ) × (J →₀ ℕ)) + ((l - e d, n), m) = ((l, n), m) :=
    Prod.ext (Prod.ext (add_sub_cancel (e d) l) (zero_add n)) (zero_add m)
  rw [TwistSeries.coeff_mul _ _ hs, Finset.sum_eq_single (((e d, 0), 0), ((l - e d, n), m))]
  · rw [bulkClass_coeff_self θ A hA c e χ he, bulkTwist_sgn]
    have h1 := (bulkTwist θ A hA c).sgn_zero_left ((l - e d, n), m)
    rw [bulkTwist_sgn] at h1
    have h2 : (-1 : ℂ) ^ bulkCrossExp θ (0 : J →₀ ℕ) m = 1 := h1
    show (-1 : ℂ) ^ bulkCrossExp θ (0 : J →₀ ℕ) m * χ d * _ = _
    rw [h2, one_mul]
  · intro p hp hne
    obtain ⟨-, -, h3⟩ := ((bulkTwist θ A hA c).mem_anti _ _).mp hp
    by_cases h0 : (bulkClass θ A hA c e χ d).coeff p.1 = 0
    · rw [h0, mul_zero, zero_mul]
    · refine absurd ?_ hne
      have h1 := bulkClass_coeff_ne_zero θ A hA c e χ d p.1 h0
      refine Prod.ext h1 ?_
      rw [h1] at h3
      have e1 : e d + p.2.1.1 = l := congrArg (fun q => q.1.1) h3
      have e2 : 0 + p.2.1.2 = n := congrArg (fun q => q.1.2) h3
      have e3 : 0 + p.2.2 = m := congrArg (fun q => q.2) h3
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · show p.2.1.1 = l - e d
        rw [← e1, add_sub_cancel_left]
      · exact (zero_add _).symm.trans e2
      · exact (zero_add _).symm.trans e3
  · intro h
    have h1 : (((e d, 0), 0) : (L × ℕ) × (J →₀ ℕ)) ∈ (bulkTwist θ A hA c).K := by
      rw [bulkTwist_mem_K]
      show (e d, 0 + 0 • c) ∈ A
      rw [zero_smul, add_zero]
      exact he d
    by_cases h2 : ((l - e d, n), m) ∈ (bulkTwist θ A hA c).K
    · exact absurd (((bulkTwist θ A hA c).mem_anti _ _).mpr ⟨h1, h2, hsum⟩) h
    · rw [f.coeff_eq_zero _ fun h' => h2 h'.1, mul_zero]

/-- The product of two class series is the class series of the sum. -/
theorem bulkClass_mul [AddMonoid D] (he : ∀ d, (e d, 0) ∈ A)
    (hadd : ∀ d d', e (d + d') = e d + e d') (hχ : ∀ d d', χ (d + d') = χ d * χ d') (d d' : D) :
    bulkClass θ A hA c e χ d * bulkClass θ A hA c e χ d' = bulkClass θ A hA c e χ (d + d') := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  obtain ⟨⟨l, n⟩, m⟩ := s
  rw [bulkClass_mul_coeff θ A hA c e χ he d _ l n m ⟨hK, hg⟩]
  by_cases h : ((l, n), m) = ((e (d + d'), 0), (0 : J →₀ ℕ))
  · have h1 : l = e (d + d') := congrArg (fun q => q.1.1) h
    have h2 : n = 0 := congrArg (fun q => q.1.2) h
    have h3 : m = 0 := congrArg (fun q => q.2) h
    subst h1 h2 h3
    rw [show e (d + d') - e d = e d' by rw [hadd, add_sub_cancel_left],
      bulkClass_coeff_self θ A hA c e χ he, bulkClass_coeff_self θ A hA c e χ he, hχ]
  · have h1 : (bulkClass θ A hA c e χ (d + d')).coeff ((l, n), m) = 0 := by
      by_contra h1
      exact h (bulkClass_coeff_ne_zero θ A hA c e χ _ _ h1)
    have h2 : (bulkClass θ A hA c e χ d').coeff ((l - e d, n), m) = 0 := by
      by_contra h2
      have h3 := bulkClass_coeff_ne_zero θ A hA c e χ _ _ h2
      have e1 : l - e d = e d' := congrArg (fun q => q.1.1) h3
      have e2 : n = 0 := congrArg (fun q => q.1.2) h3
      have e3 : m = 0 := congrArg (fun q => q.2) h3
      refine h ?_
      rw [e2, e3, hadd, ← e1, add_sub_cancel]
    rw [h1, h2, mul_zero]

/-- The series of a pair of a curve class and a monomial. -/
def bulkClassMonomial [Zero D] (x : I → L × (J →₀ ℕ) → ℂ) (p : D × (I →₀ ℕ)) :
    TwistSeries (bulkTwist θ A hA c) :=
  bulkClass θ A hA c e χ p.1 * superMonomial (fun i => bulkLift θ A hA c 0 (x i)) p.2

theorem bulkClassMonomial_def [Zero D] (x : I → L × (J →₀ ℕ) → ℂ) (p : D × (I →₀ ℕ)) :
    bulkClassMonomial θ A hA c e χ x p =
      bulkClass θ A hA c e χ p.1 * superMonomial (fun i => bulkLift θ A hA c 0 (x i)) p.2 := by
  rfl

/-- Only finitely many pairs of a curve class and a monomial have a nonzero coefficient at a
given element. -/
theorem bulkClassMonomial_finite [Zero D] [Finite I] (hfib : ∀ l : L, {d | e d = l}.Finite)
    (x : I → L × (J →₀ ℕ) → ℂ) (hx0 : ∀ i, x i 0 = 0) (s : (L × ℕ) × (J →₀ ℕ)) :
    {p : D × (I →₀ ℕ) | (bulkClassMonomial θ A hA c e χ x p).coeff s ≠ 0}.Finite := by
  refine (((bulkTwist θ A hA c).anti s).finite_toSet.biUnion fun q _ =>
    (hfib q.1.1.1).prod (bulkMonomial_finite θ A hA c x hx0 q.2)).subset fun p hp => ?_
  obtain ⟨q, hq, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ s hp
  refine Set.mem_biUnion (Finset.mem_coe.mpr hq) ⟨?_, h2⟩
  have h3 := bulkClass_coeff_ne_zero θ A hA c e χ p.1 q.1 h1
  show e p.1 = q.1.1.1
  rw [h3]

/-- Only finitely many pairs contribute to the coefficient of a product at a given element,
whatever the other factor is. -/
theorem bulkClassMonomial_mul_finite [Zero D] [Finite I] (hfib : ∀ l : L, {d | e d = l}.Finite)
    (x : I → L × (J →₀ ℕ) → ℂ) (hx0 : ∀ i, x i 0 = 0) (s : (L × ℕ) × (J →₀ ℕ)) :
    ∃ Φ : Finset (D × (I →₀ ℕ)), ∀ p ∉ Φ, ∀ f : TwistSeries (bulkTwist θ A hA c),
      (f * bulkClassMonomial θ A hA c e χ x p).coeff s = 0 := by
  have hfin := ((bulkTwist θ A hA c).anti s).finite_toSet.biUnion fun q _ =>
    bulkClassMonomial_finite θ A hA c e χ hfib x hx0 q.2
  refine ⟨hfin.toFinset, fun p hp f => ?_⟩
  by_contra h
  obtain ⟨q, hq, -, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ s h
  exact hp (hfin.mem_toFinset.mpr (Set.mem_biUnion (Finset.mem_coe.mpr hq) h2))

/-- The product of the series of two pairs is the series of the sum, up to the Koszul sign. -/
theorem bulkClassMonomial_mul [AddMonoid D] (ϑ : I → ℤ) (he : ∀ d, (e d, 0) ∈ A)
    (hadd : ∀ d d', e (d + d') = e d + e d') (hχ : ∀ d d', χ (d + d') = χ d * χ d')
    (x : I → L × (J →₀ ℕ) → ℂ)
    (hx : ∀ i j, bulkLift θ A hA c 0 (x i) * bulkLift θ A hA c 0 (x j) =
      superSwapSign ϑ i j • (bulkLift θ A hA c 0 (x j) * bulkLift θ A hA c 0 (x i)))
    (p q : D × (I →₀ ℕ)) :
    bulkClassMonomial θ A hA c e χ x p * bulkClassMonomial θ A hA c e χ x q =
      ((-1 : ℂ) ^ bulkCrossExp ϑ p.2 q.2) • bulkClassMonomial θ A hA c e χ x (p + q) := by
  unfold bulkClassMonomial
  rw [mul_assoc, ← mul_assoc (superMonomial _ p.2), bulkClass_mul_comm θ A hA c e χ q.1,
    mul_assoc (bulkClass θ A hA c e χ q.1), ← mul_assoc, bulkClass_mul θ A hA c e χ he hadd hχ,
    superMonomial_mul ϑ _ hx, mul_smul_comm]
  rfl

end

end HodgeAtoms
