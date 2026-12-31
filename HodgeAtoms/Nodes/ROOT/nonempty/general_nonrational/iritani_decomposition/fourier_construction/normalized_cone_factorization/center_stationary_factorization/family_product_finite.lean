module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Data.Set.Finite.List

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- At each exponent only finitely many products of a Novikov monomial, a coefficient of the
positive input and a monomial in the primary input are nonzero. The cone needs only finite
decompositions, not an additive rank. -/
theorem familySeries_product_finite {L J D I : Type*} [AddCommGroup L] [LinearOrder J]
    [Finite I] [LinearOrder I] (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (e : D → L) (χ : D → ℂ) (he : ∀ d, (e d, 0) ∈ A) (hfib : ∀ l, {d | e d = l}.Finite)
    (x : I → L × (J →₀ ℕ) → ℂ) (hx0 : ∀ i, x i 0 = 0)
    (w : ℕ → I → L × (J →₀ ℕ) → ℂ) (hw : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0)
    (s : L × (J →₀ ℕ)) :
    {q : (D × (I →₀ ℕ)) × (ℕ × I) |
      (novikovSeries θ A hA e χ q.1.1 * familySeries θ A hA (w q.2.1 q.2.2) *
        superMonomial (fun i => familySeries θ A hA (x i)) q.1.2).coeff s ≠ 0}.Finite := by
  by_cases hsA : s ∈ A
  swap
  · refine Set.finite_empty.subset fun q hq => ?_
    exact hq ((novikovSeries θ A hA e χ q.1.1 * familySeries θ A hA (w q.2.1 q.2.2) *
        superMonomial (fun i => familySeries θ A hA (x i)) q.1.2).coeff_eq_zero s
          fun h => hsA ((familyTwist_mem_K θ A hA s).mp h.1))
  have word_exists : ∀ (l : List I) (u : L × (J →₀ ℕ)),
      ((l.map fun i => familySeries θ A hA (x i)).prod).coeff u ≠ 0 →
      ∃ ys : List (L × (J →₀ ℕ)), ys.length = l.length ∧
        (∀ y ∈ ys, y ∈ A ∧ y ≠ 0) ∧ ys.sum = u := by
    intro l
    induction l with
    | nil =>
      intro u hu
      refine ⟨[], rfl, fun y hy => absurd hy List.not_mem_nil, ?_⟩
      rw [List.map_nil, List.prod_nil, TwistSeries.coeff_one] at hu
      have h0 : u = 0 := by
        by_contra h0
        exact hu (ite_eq_right h0)
      rw [h0, List.sum_nil]
    | cons i l ih =>
      intro u hu
      rw [List.map_cons, List.prod_cons] at hu
      obtain ⟨p, hp, h1, h2⟩ :=
        TwistSeries.exists_of_coeff_mul_ne_zero (familySeries θ A hA (x i))
          ((l.map fun i => familySeries θ A hA (x i)).prod) u hu
      obtain ⟨ys, hlen, hys, hsum⟩ := ih p.2 h2
      obtain ⟨hpK1, -, hpSum⟩ := ((familyTwist θ A hA).mem_anti u p).mp hp
      have hp1A : p.1 ∈ A := (familyTwist_mem_K θ A hA p.1).mp hpK1
      have hxi : x i p.1 ≠ 0 := by
        have hc := familySeries_coeff θ A hA (x i) p.1
        rw [hc] at h1
        by_cases hgood : p.1 ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good p.1
        · rw [ite_eq_left hgood] at h1
          exact h1
        · rw [ite_eq_right hgood] at h1
          exact absurd rfl h1
      have hp1ne : p.1 ≠ 0 := by
        intro h0
        exact hxi (by rw [h0]; exact hx0 i)
      refine ⟨p.1 :: ys, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hp1A, hp1ne⟩
        · exact hys y hy
      · rw [List.sum_cons, hsum, hpSum]
  let Lists : Set (List (L × (J →₀ ℕ))) :=
    ⋃ p ∈ ((familyTwist θ A hA).anti s : Set ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)))),
      if hp : p.2 ∈ A then
        {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = p.2}
      else ∅
  have hListsFin : Lists.Finite := by
    refine ((familyTwist θ A hA).anti s).finite_toSet.biUnion ?_
    intro p hp
    have hpK2 : p.2 ∈ (familyTwist θ A hA).K :=
      ((familyTwist θ A hA).mem_anti s p).mp (Finset.mem_coe.mp hp) |>.2.1
    have hp2A : p.2 ∈ A := (familyTwist_mem_K θ A hA p.2).mp hpK2
    rw [dite_eq_left hp2A]
    exact hA p.2 hp2A
  obtain ⟨n, hn⟩ := (hListsFin.image List.length).bddAbove
  let FP : Set (I →₀ ℕ) :=
    (fun l : List I => Multiset.toFinsupp (l : Multiset I)) '' {l : List I | l.length ≤ n}
  have hFP : FP.Finite := (List.finite_length_le I n).image _
  let bound : L × (J →₀ ℕ) → ℕ := fun u => Classical.choose (hw u)
  have hbound : ∀ u k t, bound u ≤ k → w k t u = 0 := fun u k t hk =>
    Classical.choose_spec (hw u) k hk t
  let Qset : Set ((D × (I →₀ ℕ)) × (ℕ × I)) :=
    ⋃ p ∈ ((familyTwist θ A hA).anti s : Set ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)))),
      ⋃ r ∈ ((familyTwist θ A hA).anti p.1 : Set ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)))),
        ({d : D | e d = r.1.1} ×ˢ FP) ×ˢ
          ({k : ℕ | k < bound r.2} ×ˢ (Set.univ : Set I))
  have hQfinite : Qset.Finite := by
    refine ((familyTwist θ A hA).anti s).finite_toSet.biUnion ?_
    intro p hp
    refine ((familyTwist θ A hA).anti p.1).finite_toSet.biUnion ?_
    intro r hr
    exact ((hfib r.1.1).prod hFP).prod
      ((Set.finite_lt_nat (bound r.2)).prod Set.finite_univ)
  refine hQfinite.subset ?_
  intro q hq
  obtain ⟨p, hp, hp1, hp2⟩ :=
    TwistSeries.exists_of_coeff_mul_ne_zero
      (novikovSeries θ A hA e χ q.1.1 * familySeries θ A hA (w q.2.1 q.2.2))
      (superMonomial (fun i => familySeries θ A hA (x i)) q.1.2) s hq
  obtain ⟨r, hr, hr1, hr2⟩ :=
    TwistSeries.exists_of_coeff_mul_ne_zero
      (novikovSeries θ A hA e χ q.1.1)
      (familySeries θ A hA (w q.2.1 q.2.2)) p.1 hp1
  have hpSum : p.1 + p.2 = s := ((familyTwist θ A hA).mem_anti s p).mp hp |>.2.2
  have hpK2 : p.2 ∈ (familyTwist θ A hA).K := ((familyTwist θ A hA).mem_anti s p).mp hp |>.2.1
  have hp2A : p.2 ∈ A := (familyTwist_mem_K θ A hA p.2).mp hpK2
  have hr1eq : r.1 = (e q.1.1, 0) :=
    novikovSeries_coeff_ne_zero θ A hA e χ q.1.1 r.1 hr1
  have hw_ne : w q.2.1 q.2.2 r.2 ≠ 0 := by
    have hc := familySeries_coeff θ A hA (w q.2.1 q.2.2) r.2
    rw [hc] at hr2
    by_cases hgood : r.2 ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good r.2
    · rw [ite_eq_left hgood] at hr2
      exact hr2
    · rw [ite_eq_right hgood] at hr2
      exact absurd rfl hr2
  have hp2' := hp2
  rw [superMonomial_def] at hp2'
  obtain ⟨ys, hyslen, hysprop, hyssum⟩ := word_exists
    (q.1.2.toMultiset.sort (· ≤ ·)) p.2 hp2'
  have hysLists : ys ∈ Lists := by
    refine Set.mem_biUnion (Finset.mem_coe.mpr hp) ?_
    rw [dite_eq_left hp2A]
    exact ⟨hysprop, hyssum⟩
  have hyslength : ys.length ≤ n := hn ⟨ys, hysLists, rfl⟩
  have hsortlen : (q.1.2.toMultiset.sort (· ≤ ·)).length ≤ n := by
    rw [← hyslen]
    exact hyslength
  have hmemon : q.1.2 ∈ FP := by
    change ∃ l : List I, l.length ≤ n ∧
      Multiset.toFinsupp (l : Multiset I) = q.1.2
    refine ⟨q.1.2.toMultiset.sort (· ≤ ·), hsortlen, ?_⟩
    show Multiset.toFinsupp ((q.1.2.toMultiset.sort (· ≤ ·) : List I) : Multiset I) = q.1.2
    rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
  have hkmem : q.2.1 ∈ ({k : ℕ | k < bound r.2} : Set ℕ) := by
    show q.2.1 < bound r.2
    by_contra hnot
    exact hw_ne (hbound r.2 q.2.1 q.2.2 (not_lt.mp hnot))
  refine Set.mem_biUnion (Finset.mem_coe.mpr hp) ?_
  refine Set.mem_biUnion (Finset.mem_coe.mpr hr) ?_
  refine Set.mem_prod.mpr ⟨?_, ?_⟩
  · refine Set.mem_prod.mpr ⟨?_, hmemon⟩
    show e q.1.1 = r.1.1
    exact (congrArg (fun z : L × (J →₀ ℕ) => z.1) hr1eq).symm
  · exact Set.mem_prod.mpr ⟨hkmem, Set.mem_univ _⟩

end HodgeAtoms
