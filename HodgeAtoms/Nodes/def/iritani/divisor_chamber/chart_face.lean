module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.chamber_face

public section

namespace HodgeAtoms

open scoped Classical in
/-- On either chamber the grading reduces the full face condition to the two constant
terms and the primary coefficient at the weight-two generator. -/
theorem FourierChartFactors.normalized_on_face {F G J : Type} [TopologicalSpace F]
    [AddCommGroup G] (Q C : AddSubmonoid G) (s q : G)
    (hC : C = Q ⊔ AddSubmonoid.closure {s} ⊔ AddSubmonoid.closure {q})
    (wt : G →+ ℤ) (hs : wt s = 2) (bulk : J → ℤ)
    (v : FourierChartFactors F G J C wt bulk)
    (h0 : v.primary 0 0 = 0) (hv : v.regular 0 0 = 1) (h1 : v.primary s 0 = 1)
    (l : G) (hl : l ∈ C ∧ l - q ∉ C ∧ ∀ d ∈ Q, d ≠ 0 → l - d ∉ C) :
    v.primary l 0 = (if l = s then 1 else 0) ∧
      v.regular l 0 = (if l = 0 then 1 else 0) := by
  obtain ⟨n, hn⟩ := (divisorChamberFace_summand Q C s q hC l hl l hl.1
    (by rw [sub_self]; exact C.zero_mem)).2
  have hw : wt l = (n : ℤ) * 2 := by rw [← hn, map_nsmul, hs, nsmul_eq_mul]
  have hn0 (h : l ≠ 0) : n ≠ 0 := by
    rintro rfl
    exact h (hn.symm.trans (zero_nsmul _))
  constructor
  · by_cases he : l = s
    · rw [ite_eq_left he, he, h1]
    · rw [ite_eq_right he]
      by_cases hz : l = 0
      · rw [hz, h0]
      have hn1 : n ≠ 1 := by
        rintro rfl
        exact he (hn.symm.trans (one_nsmul _))
      have hnpos := hn0 hz
      apply DirectSum.ext
      intro i
      change (v.primary l 0) i = 0
      by_contra h
      have hd := v.primary_degree l 0 i h
      rw [Finsupp.sum_zero_index, hw] at hd
      omega
  · by_cases he : l = 0
    · rw [ite_eq_left he, he, hv]
    · rw [ite_eq_right he]
      have hnpos := hn0 he
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      apply DirectSum.ext
      intro i
      change ((v.regular l 0).coeff k) i = 0
      by_contra h
      have hd := v.regular_degree l 0 k i h
      rw [Finsupp.sum_zero_index, hw] at hd
      omega

end HodgeAtoms
