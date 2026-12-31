module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.rank_ge
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {G : Type*} [AddCommMonoid G] {T : TwistData G}
    {I : Type*} [LinearOrder I]
variable {D V : Type*} [AddCommMonoid D] [Fintype I] [AddCommGroup V] [Module ℂ V]

/-- The effect at one exponent `s` of changing `x` and `w` by series of rank at least that of
`s`: the regular factor changes the value by its own coefficient, and the `z`-free factor by
`z⁻¹ c` times its change. -/
theorem twistValue_triangular {rk : G →+ ℤ} (hpos : ∀ g ∈ T.K, g ≠ 0 → 0 < rk g)
    {E : D → TwistSeries T} (hE0 : E 0 = 1) (hE : ∀ d, d ≠ 0 → (E d).RankGE rk 1)
    {x x' : I → TwistSeries T} {w w' : ℕ → I → TwistSeries T}
    (h : TwistFinite rk E x w) (h' : TwistFinite rk E x' w')
    (S : I → D × (I →₀ ℕ) → ℕ → V) (β : I → V) (u : I → ℂ) (c : ℂ)
    (hS0 : ∀ t j, S t (0, 0) j = if j = 0 then β t else 0)
    (hS1 : ∀ i j, ∑ t, u t • S t (0, Finsupp.single i 1) j = if j = 1 then β i else 0)
    (hw0 : ∀ k t, (w k t).coeff 0 = if k = 0 then c * u t else 0)
    {s : G} (hs : s ≠ 0)
    (hdx : ∀ i, (x' i - x i).RankGE rk (rk s))
    (hdw : ∀ k t, (w' k t - w k t).RankGE rk (rk s)) (n : ℤ) :
    twistValue E S x' w' n s = twistValue E S x w n s +
      if 0 ≤ n then ∑ t, (w' n.toNat t - w n.toNat t).coeff s • β t
      else if n = -1 then c • ∑ i, (x' i - x i).coeff s • β i else 0 := by
  by_cases hsK : s ∈ T.K ∧ T.good s
  swap
  · have hz : ∀ (y : I → TwistSeries T) (v : ℕ → I → TwistSeries T),
        twistValue E S y v n s = 0 := by
      intro y v
      rw [twistValue_def]
      refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
      rw [TwistSeries.coeff_eq_zero _ s hsK, zero_smul, ite_self]
    have hz' : ∀ f : TwistSeries T, f.coeff s = 0 := fun f => f.coeff_eq_zero s hsK
    rw [hz, hz]
    simp only [hz', zero_smul, Finset.sum_const_zero, smul_zero, ite_self, add_zero]
  have hs0 : 0 < rk s := hpos s hsK.1 hs
  have hx1 : ∀ i, (x i).RankGE rk 1 :=
    fun i => TwistSeries.RankGE.of_forall (fun g hg => h.pos_x i g hg)
  have hx1' : ∀ i, (x' i).RankGE rk 1 :=
    fun i => TwistSeries.RankGE.of_forall (fun g hg => h'.pos_x i g hg)
  have hall : ∀ f : TwistSeries T, f.RankGE rk 0 := TwistSeries.RankGE.of_nonneg h.nonneg
  -- the change of one summand
  let ω : ℕ → I → ℂ := fun k t => (w' k t - w k t).coeff s
  let ξ : I → ℂ := fun i => (x' i - x i).coeff s
  have hsub : ∀ f g : TwistSeries T, ∀ s, (f - g).coeff s = f.coeff s - g.coeff s := by
    intro f g s
    rw [sub_eq_add_neg, TwistSeries.coeff_add, TwistSeries.coeff_neg, sub_eq_add_neg]
  have hEw : ∀ d k t, d ≠ 0 → (E d * w k t).coeff 0 = 0 := fun d k t hd =>
    (((hE d hd).mul (hall (w k t))).mono (by omega : (1 : ℤ) ≤ 1 + 0)).coeff_eq_zero (by
      rw [map_zero]
      exact one_pos)
  have hchange : ∀ (d : D) (P : I →₀ ℕ) (k : ℕ) (t : I),
      (E d * w' k t * superMonomial x' P).coeff s =
        (E d * w k t * superMonomial x P).coeff s +
          ((if d = 0 ∧ P = 0 then ω k t else 0) +
            ∑ i, if d = 0 ∧ P = Finsupp.single i 1 then
              (if k = 0 then c * u t else 0) * ξ i else 0) := by
    intro d P k t
    have hsplit : E d * w' k t * superMonomial x' P = E d * w k t * superMonomial x P +
        (E d * (w' k t - w k t) * superMonomial x' P +
          E d * w k t * (superMonomial x' P - superMonomial x P)) := by
      simp only [mul_sub, sub_mul]
      abel
    rw [hsplit, TwistSeries.coeff_add, TwistSeries.coeff_add]
    congr 1
    have hdegx' : (superMonomial x' P).RankGE rk P.degree :=
      TwistSeries.RankGE.of_forall (degree_le_rank_of_superMonomial h'.pos_x P)
    congr 1
    · -- the change of `w`
      by_cases hP : P = 0
      · subst hP
        rw [superMonomial_zero, mul_one, (hdw k t).coeff_mul_left hpos]
        by_cases hd : d = 0
        · rw [ite_eq_left ⟨hd, rfl⟩, hd, hE0, TwistSeries.coeff_one, ite_eq_left rfl, one_mul]
        · rw [ite_eq_right fun h => hd h.1, (hE d hd).coeff_eq_zero (by
            rw [map_zero]
            exact one_pos), zero_mul]
      · rw [ite_eq_right fun h => hP h.2]
        have hP1 : 1 ≤ P.degree := Nat.one_le_iff_ne_zero.mpr fun h0 =>
          hP ((Finsupp.degree_eq_zero_iff P).mp h0)
        refine (((hall (E d)).mul (hdw k t)).mul hdegx').coeff_eq_zero ?_
        have : (1 : ℤ) ≤ P.degree := by exact_mod_cast hP1
        omega
    · -- the change of `x`
      have hr := rankGE_superMonomial_sub x x' (rk s) hx1 hx1' hdx P
      by_cases hP1 : ∃ i, P = Finsupp.single i 1
      · obtain ⟨i, rfl⟩ := hP1
        have hm : ∀ y : I → TwistSeries T, superMonomial y (Finsupp.single i 1) = y i := by
          intro y
          have h1 := superMonomial_add_single_of_le y 0 i fun j hj => absurd rfl hj
          rwa [zero_add, superMonomial_zero, mul_one] at h1
        rw [hm, hm, (hdx i).coeff_mul_left hpos]
        rw [Finset.sum_eq_single i]
        · by_cases hd : d = 0
          · rw [ite_eq_left ⟨hd, rfl⟩, hd, hE0, one_mul, hw0]
          · rw [ite_eq_right fun h => hd h.1, hEw d k t hd, zero_mul]
        · intro j _ hj
          refine ite_eq_right fun h => hj ?_
          have h1 := DFunLike.congr_fun h.2 j
          by_contra hij
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at h1
          exact absurd h1 zero_ne_one
        · exact fun h => absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hP1 ⟨i, h.2⟩]
        by_cases hP : P = 0
        · rw [hP, superMonomial_zero, superMonomial_zero, sub_self, mul_zero,
            TwistSeries.coeff_zero]
        · have hdeg : 2 ≤ P.degree := by
            by_contra hlt
            have h0 : P.degree ≠ 0 := fun h0 => hP ((Finsupp.degree_eq_zero_iff P).mp h0)
            have h1 : P.degree = 1 := by omega
            exact hP1 (exists_eq_single_of_degree_eq_one P h1)
          refine ((hall _).mul hr).coeff_eq_zero ?_
          have : (2 : ℤ) ≤ P.degree := by exact_mod_cast hdeg
          omega
  -- a common finite set of indices
  obtain ⟨F₁, hF₁⟩ := h.exists_finset_coeff s
  obtain ⟨F₂, hF₂⟩ := h'.exists_finset_coeff s
  obtain ⟨K₁, hK₁⟩ := h.bound_w s
  obtain ⟨K₂, hK₂⟩ := h'.bound_w s
  let K : ℕ := K₁ + K₂ + 1
  have hωK : ∀ k t, K ≤ k → ω k t = 0 := by
    intro k t hk
    show (w' k t - w k t).coeff s = 0
    rw [hsub, hK₁ k (by omega) t, hK₂ k (by omega) t, sub_self]
  let Z : Finset (D × (I →₀ ℕ)) :=
    insert (0, 0) (Finset.univ.image fun i : I => (0, Finsupp.single i 1))
  let F := F₁ ∪ F₂ ∪ Z ×ˢ (Finset.range K ×ˢ Finset.univ)
  have hF1 : ∀ q ∉ F, (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff s = 0 :=
    fun q hq => hF₁ q fun h => hq (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hF2 : ∀ q ∉ F, (E q.1.1 * w' q.2.1 q.2.2 * superMonomial x' q.1.2).coeff s = 0 :=
    fun q hq => hF₂ q fun h => hq (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  rw [twistValue_eq_sum E S x w n s F hF1, twistValue_eq_sum E S x' w' n s F hF2]
  let A : (D × (I →₀ ℕ)) × (ℕ × I) → V := fun q => if q.1 = (0, 0) then
    if n ≤ (q.2.1 : ℤ) then ω q.2.1 q.2.2 • S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0 else 0
  let B : I → (D × (I →₀ ℕ)) × (ℕ × I) → V := fun i q => if q.1 = (0, Finsupp.single i 1) then
    if n ≤ (q.2.1 : ℤ) then ((if q.2.1 = 0 then c * u q.2.2 else 0) * ξ i) •
      S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0 else 0
  have hterm : ∀ q ∈ F, (if n ≤ (q.2.1 : ℤ) then
      (E q.1.1 * w' q.2.1 q.2.2 * superMonomial x' q.1.2).coeff s •
        S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0) =
      (if n ≤ (q.2.1 : ℤ) then (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff s •
        S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0) + (A q + ∑ i, B i q) := by
    rintro ⟨⟨d, P⟩, ⟨k, t⟩⟩ -
    dsimp only [A, B]
    by_cases hn : n ≤ (k : ℤ)
    · simp only [ite_eq_left hn]
      rw [hchange d P k t, add_smul, add_smul, Finset.sum_smul]
      congr 1
      congr 1
      · by_cases h0 : d = 0 ∧ P = 0
        · rw [ite_eq_left h0, ite_eq_left (Prod.ext h0.1 h0.2)]
        · rw [ite_eq_right h0, ite_eq_right fun h => h0 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
            zero_smul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h0 : d = 0 ∧ P = Finsupp.single i 1
        · rw [ite_eq_left h0, ite_eq_left (Prod.ext h0.1 h0.2)]
        · rw [ite_eq_right h0, ite_eq_right fun h => h0 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
            zero_smul]
    · simp only [ite_eq_right hn, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  -- sums over a single `(d, P)`
  have hsingle : ∀ (p : D × (I →₀ ℕ)) (_ : p ∈ Z) (g : ℕ × I → V)
      (_ : ∀ r, K ≤ r.1 → g r = 0),
      ∑ q ∈ F, (if q.1 = p then g q.2 else 0) = ∑ k ∈ Finset.range K, ∑ t, g (k, t) := by
    intro p hp g hg
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_of_injOn (fun r => (p, r)) (fun r _ r' _ h => congrArg Prod.snd h) ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp, hr⟩))
    · rintro ⟨p', r⟩ _ hr
      by_cases hpp : p' = p
      · subst hpp
        refine (ite_eq_left rfl).trans (hg r ?_)
        by_contra hlt
        exact hr ⟨r, Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (not_le.mp hlt), Finset.mem_univ _⟩), rfl⟩
      · exact ite_eq_right hpp
    · intro r _
      exact (ite_eq_left rfl).symm
  have hA : ∑ q ∈ F, A q = if 0 ≤ n then ∑ t, ω n.toNat t • β t else 0 := by
    have h1 := hsingle (0, 0) (Finset.mem_insert_self _ _)
      (fun r => if n ≤ (r.1 : ℤ) then ω r.1 r.2 • S r.2 (0, 0) ((r.1 : ℤ) - n).toNat else 0)
      fun r hr => by rw [hωK r.1 r.2 hr, zero_smul, ite_self]
    have h2 : ∑ q ∈ F, A q = ∑ q ∈ F, (if q.1 = (0, 0) then
        if n ≤ (q.2.1 : ℤ) then ω q.2.1 q.2.2 • S q.2.2 (0, 0) ((q.2.1 : ℤ) - n).toNat
          else 0 else 0) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [A]
      by_cases hq : q.1 = (0, 0)
      · rw [hq]
      · rw [ite_eq_right hq, ite_eq_right hq]
    rw [h2, h1]
    by_cases hn : 0 ≤ n
    · rw [ite_eq_left hn, Finset.sum_eq_single n.toNat]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [ite_eq_left (by omega), hS0, ite_eq_left (by omega)]
      · intro k _ hk
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hnk : n ≤ (k : ℤ)
        · rw [ite_eq_left hnk, hS0, ite_eq_right (by omega), smul_zero]
        · exact ite_eq_right hnk
      · intro hk
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Finset.mem_range, not_lt] at hk
        rw [hωK _ t hk, zero_smul, ite_self]
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_left (by omega), hS0, ite_eq_right (by omega), smul_zero]
  have hB : ∀ i, ∑ q ∈ F, B i q = if n = -1 then (c * ξ i) • β i else 0 := by
    intro i
    have h1 := hsingle (0, Finsupp.single i 1)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      (fun r => if n ≤ (r.1 : ℤ) then ((if r.1 = 0 then c * u r.2 else 0) * ξ i) •
        S r.2 (0, Finsupp.single i 1) ((r.1 : ℤ) - n).toNat else 0)
      fun r hr => by rw [ite_eq_right (show ¬ r.1 = 0 by omega), zero_mul, zero_smul, ite_self]
    have h2 : ∑ q ∈ F, B i q = ∑ q ∈ F, (if q.1 = (0, Finsupp.single i 1) then
        if n ≤ (q.2.1 : ℤ) then ((if q.2.1 = 0 then c * u q.2.2 else 0) * ξ i) •
          S q.2.2 (0, Finsupp.single i 1) ((q.2.1 : ℤ) - n).toNat else 0 else 0) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [B]
      by_cases hq : q.1 = (0, Finsupp.single i 1)
      · rw [hq]
      · rw [ite_eq_right hq, ite_eq_right hq]
    rw [h2, h1, Finset.sum_eq_single 0]
    · rw [Finset.sum_congr rfl fun t _ => by rw [ite_eq_left rfl]]
      by_cases hn : n ≤ ((0 : ℕ) : ℤ)
      · rw [Finset.sum_congr rfl fun t _ => ite_eq_left hn]
        have h3 : ∑ t, (c * u t * ξ i) • S t (0, Finsupp.single i 1) (((0 : ℕ) : ℤ) - n).toNat =
            (c * ξ i) • ∑ t, u t • S t (0, Finsupp.single i 1) (((0 : ℕ) : ℤ) - n).toNat := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [smul_smul]
          congr 1
          ring
        rw [h3, hS1]
        by_cases h4 : n = -1
        · rw [ite_eq_left h4, ite_eq_left (by omega)]
        · rw [ite_eq_right h4, ite_eq_right (by omega), smul_zero]
      · rw [ite_eq_right (show ¬ n = -1 by omega)]
        exact Finset.sum_eq_zero fun t _ => ite_eq_right hn
    · intro k _ hk
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right hk, zero_mul, zero_smul, ite_self]
    · intro hk
      exact absurd (Finset.mem_range.mpr (by omega)) hk
  rw [hA, Finset.sum_comm, Finset.sum_congr rfl fun i _ => hB i]
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn,
      Finset.sum_eq_zero fun i _ => ite_eq_right (show ¬ n = -1 by omega), add_zero]
  · rw [ite_eq_right hn, ite_eq_right hn, zero_add]
    by_cases hn1 : n = -1
    · rw [ite_eq_left hn1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left hn1, smul_smul]
    · rw [ite_eq_right hn1]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right hn1

end

end HodgeAtoms
