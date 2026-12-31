module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

/-- Only finitely many pairs `(a, n)` have a nonzero coefficient in a finitely
supported family of polynomials. -/
theorem finite_coeff_ne_zero_set {A : Type*} (s : A →₀ Polynomial ℂ) :
    {q : A × ℕ | (s q.1).coeff q.2 ≠ 0}.Finite := by
  refine Set.Finite.subset
    ((s.support.finite_toSet).prod
      (Set.finite_Iic (s.support.sup fun a => (s a).natDegree))) ?_
  rintro ⟨a, n⟩ hq
  have ha : s a ≠ 0 := fun h0 => hq (by simp [h0])
  have hsupp : a ∈ s.support := Finsupp.mem_support_iff.mpr ha
  refine ⟨Finset.mem_coe.mpr hsupp, ?_⟩
  refine le_trans (Polynomial.le_natDegree_of_ne_zero hq) ?_
  exact Finset.le_sup (f := fun a => (s a).natDegree) hsupp

/-- A nonzero finite sum has a nonzero term. -/
theorem finsum_ne_zero_exists {ι V : Type*} [AddCommMonoid V] {f : ι → V}
    (h : (∑ᶠ i, f i) ≠ 0) : ∃ i, f i ≠ 0 :=
  TauCeti.exists_ne_zero_of_finsum_ne_zero h

/-- After an additive map, a nonzero finite sum has a term whose image is
nonzero. -/
theorem finsum_ne_zero_exists_map {ι V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (L : V →+ W) {f : ι → V} (h : L (∑ᶠ i, f i) ≠ 0) : ∃ i, L (f i) ≠ 0 := by
  by_cases hfin : (Function.support f).Finite
  · have hsub : Function.support f ⊆ ↑hfin.toFinset := by
      intro i hi
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact hi
    rw [finsum_eq_sum_of_support_subset f hsub, map_sum] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, hi⟩
  · have hz : (∑ᶠ i, f i) = 0 := finsum_of_infinite_support hfin
    rw [hz, map_zero] at h
    exact absurd rfl h

open scoped Classical in
/-- The convolution sign of `m₀` inside `m` is nonzero only when `m₀ ≤ m` and
`m` has no repeated odd variable. -/
theorem convolutionSign_ne_zero {J : Type*} [LinearOrder J] (θ : J → ℤ)
    (m₀ m : J →₀ ℕ)
    (h : (if m₀ ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
      bulkKoszulSign θ (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get
      else 0) ≠ 0) :
    m₀ ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 := by
  by_contra hc
  exact h (ite_eq_right hc)

/-- Reindex a convolution sum over pairs `m₁ + m₂ = m` and then over `q` as a
single sum over `(d₀, m₀, q)`. -/
theorem finsum_convolution_eq {D J A V : Type*} [AddCommGroup V] {m : J →₀ ℕ}
    (sign : (J →₀ ℕ) → (J →₀ ℕ) → ℤ) (g : D → (J →₀ ℕ) → A → V)
    (hg0 : ∀ (d0 : D) (m0 : J →₀ ℕ) (q : A), ¬ m0 ≤ m →
      sign m0 (m - m0) • g d0 m0 q = 0)
    (hgfinq : ∀ (d0 : D) (m0 : J →₀ ℕ), {q : A | g d0 m0 q ≠ 0}.Finite)
    (hgfin : {t : D × (J →₀ ℕ) × A |
      sign t.2.1 (m - t.2.1) • g t.1 t.2.1 t.2.2 ≠ 0}.Finite) :
    (∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
      sign s.2.1.1 s.2.1.2 • ∑ᶠ q, g s.1 s.2.1.1 q)
      = ∑ᶠ t : D × (J →₀ ℕ) × A, sign t.2.1 (m - t.2.1) • g t.1 t.2.1 t.2.2 := by
  classical
  set G : D × (J →₀ ℕ) × A → V :=
    fun t => sign t.2.1 (m - t.2.1) • g t.1 t.2.1 t.2.2 with hG
  set ψ : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × A →
      D × (J →₀ ℕ) × A :=
    fun p => (p.1.1, p.1.2.1.1, p.2) with hψ
  have hψinj : Function.Injective ψ := by
    intro ⟨⟨d1, ⟨⟨m1, m2⟩, h1⟩⟩, q1⟩ ⟨⟨d2, ⟨⟨n1, n2⟩, h2⟩⟩, q2⟩ h
    simp only [hψ, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hm2 : m2 = n2 := add_left_cancel (h1.trans h2.symm)
    subst hm2
    rfl
  have hterm : ∀ p, sign p.1.2.1.1 p.1.2.1.2 • g p.1.1 p.1.2.1.1 p.2 = G (ψ p) := by
    rintro ⟨⟨d, ⟨⟨m0, m2⟩, hm⟩⟩, q⟩
    have hsub : m - m0 = m2 := by
      ext j
      have hj : m0 j + m2 j = m j := by
        have hjm : (m0 + m2) j = m j := by rw [hm]
        exact hjm
      show m j - m0 j = m2 j
      omega
    show sign m0 m2 • g d m0 q = sign m0 (m - m0) • g d m0 q
    rw [hsub]
  have hfinF : Function.HasFiniteSupport
      (fun p : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × A =>
        sign p.1.2.1.1 p.1.2.1.2 • g p.1.1 p.1.2.1.1 p.2) := by
    have hgfin' : (Function.support G).Finite := hgfin
    refine Set.Finite.subset (hgfin'.preimage hψinj.injOn) ?_
    intro p hp
    rw [Function.mem_support] at hp
    show G (ψ p) ≠ 0
    rw [← hterm p]
    exact hp
  calc (∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        sign s.2.1.1 s.2.1.2 • ∑ᶠ q, g s.1 s.2.1.1 q)
      = ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          ∑ᶠ q, sign s.2.1.1 s.2.1.2 • g s.1 s.2.1.1 q :=
        finsum_congr fun s => smul_finsum' _ (hgfinq s.1 s.2.1.1)
    _ = ∑ᶠ p : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × A,
          sign p.1.2.1.1 p.1.2.1.2 • g p.1.1 p.1.2.1.1 p.2 :=
        (finsum_curry _ hfinF).symm
    _ = ∑ᶠ p, G (ψ p) := finsum_congr fun p => hterm p
    _ = ∑ᶠ t, G t := TauCeti.finsum_comp_eq_of_injective hψinj G (by
        rintro ⟨d0, m0, q⟩ ht
        show sign m0 (m - m0) • g d0 m0 q = 0
        refine hg0 d0 m0 q fun hm0 => ht ?_
        exact ⟨⟨(d0, ⟨⟨m0, m - m0⟩, add_tsub_cancel_of_le hm0⟩), q⟩, rfl⟩)
    _ = _ := rfl

open scoped Classical in
/-- Reindex a convolution sum over pairs `d₀ + d' = d`, `m₀ + m' = m` and then
over `q` as a single sum over `(d₀, m₀, q)`, where the term at `(d₀, m₀, q)`
uses the unique `d'` with `d₀ + d' = d` when one exists. -/
theorem finsum_convolution_eq_master {D J A V : Type*} [AddCommMonoid D]
    [AddCommGroup V] (hcancel : ∀ {a b c : D}, a + b = a + c → b = c)
    {d : D} {m : J →₀ ℕ}
    (sign : (J →₀ ℕ) → (J →₀ ℕ) → ℤ)
    (g : D → D → (J →₀ ℕ) → (J →₀ ℕ) → A → V)
    (hg0 : ∀ (d0 d' : D) (m0 : J →₀ ℕ) (q : A), ¬ m0 ≤ m →
      sign m0 (m - m0) • g d0 d' m0 (m - m0) q = 0)
    (hgfinq : ∀ (d0 d' : D) (m0 m' : J →₀ ℕ), {q : A | g d0 d' m0 m' q ≠ 0}.Finite)
    (hgfin : {t : D × (J →₀ ℕ) × A |
      (if h : ∃ d', d = t.1 + d' then
        sign t.2.1 (m - t.2.1) • g t.1 h.choose t.2.1 (m - t.2.1) t.2.2
        else 0) ≠ 0}.Finite) :
    (∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) //
        s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
      sign s.1.2.1 s.1.2.2 • ∑ᶠ q, g s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 q)
      = ∑ᶠ t : D × (J →₀ ℕ) × A,
          if h : ∃ d', d = t.1 + d' then
            sign t.2.1 (m - t.2.1) • g t.1 h.choose t.2.1 (m - t.2.1) t.2.2
            else 0 := by
  classical
  set G : D × (J →₀ ℕ) × A → V := fun t =>
    if h : ∃ d', d = t.1 + d' then
      sign t.2.1 (m - t.2.1) • g t.1 h.choose t.2.1 (m - t.2.1) t.2.2
      else 0 with hG
  set ψ : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) //
        s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m} × A →
      D × (J →₀ ℕ) × A :=
    fun p => (p.1.1.1.1, p.1.1.2.1, p.2) with hψ
  have hψinj : Function.Injective ψ := by
    intro ⟨⟨⟨⟨d1, e1⟩, ⟨m1, m2⟩⟩, h1⟩, q1⟩ ⟨⟨⟨⟨d2, e2⟩, ⟨n1, n2⟩⟩, h2⟩, q2⟩ h
    simp only [hψ, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have he : e1 = e2 := hcancel (h1.1.trans h2.1.symm)
    have hm2 : m2 = n2 := add_left_cancel (h1.2.trans h2.2.symm)
    subst he hm2
    rfl
  have hterm : ∀ p, sign p.1.1.2.1 p.1.1.2.2 •
        g p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2 = G (ψ p) := by
    rintro ⟨⟨⟨⟨d0, d'⟩, ⟨m0, m2⟩⟩, h⟩, q⟩
    have hsub : m - m0 = m2 := by
      ext j
      have hj : m0 j + m2 j = m j := by
        have hjm : (m0 + m2) j = m j := by rw [h.2]
        exact hjm
      show m j - m0 j = m2 j
      omega
    have hchoose : (⟨d', h.1.symm⟩ : ∃ d'', d = d0 + d'').choose = d' :=
      hcancel ((⟨d', h.1.symm⟩ : ∃ d'', d = d0 + d'').choose_spec.symm.trans h.1.symm)
    show sign m0 m2 • g d0 d' m0 m2 q =
      if h : ∃ d'', d = d0 + d'' then
        sign m0 (m - m0) • g d0 h.choose m0 (m - m0) q else 0
    rw [dite_eq_left ⟨d', h.1.symm⟩, hchoose, hsub]
  have hfinF : Function.HasFiniteSupport
      (fun p : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) //
            s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m} × A =>
        sign p.1.1.2.1 p.1.1.2.2 •
          g p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2) := by
    have hgfin' : (Function.support G).Finite := hgfin
    refine Set.Finite.subset (hgfin'.preimage hψinj.injOn) ?_
    intro p hp
    rw [Function.mem_support] at hp
    show G (ψ p) ≠ 0
    rw [← hterm p]
    exact hp
  calc (∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) //
          s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
        sign s.1.2.1 s.1.2.2 • ∑ᶠ q, g s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 q)
      = ∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) //
            s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
          ∑ᶠ q, sign s.1.2.1 s.1.2.2 •
            g s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 q :=
        finsum_congr fun s => smul_finsum' _ (hgfinq _ _ _ _)
    _ = ∑ᶠ p : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) //
            s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m} × A,
          sign p.1.1.2.1 p.1.1.2.2 •
            g p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2 :=
        (finsum_curry _ hfinF).symm
    _ = ∑ᶠ p, G (ψ p) := finsum_congr fun p => hterm p
    _ = ∑ᶠ t, G t := TauCeti.finsum_comp_eq_of_injective hψinj G (by
        rintro ⟨d0, m0, q⟩ ht
        show (if h : ∃ d', d = d0 + d' then
          sign m0 (m - m0) • g d0 h.choose m0 (m - m0) q else 0) = 0
        by_cases hd : ∃ d', d = d0 + d'
        · rw [dite_eq_left hd]
          refine hg0 d0 hd.choose m0 q fun hm0 => ht ?_
          exact ⟨⟨⟨(((d0, hd.choose), (m0, m - m0))),
            ⟨hd.choose_spec.symm, add_tsub_cancel_of_le hm0⟩⟩, q⟩, rfl⟩
        · rw [dite_eq_right hd])
    _ = _ := rfl

end HodgeAtoms
