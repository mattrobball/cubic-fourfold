module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg.api
public section

namespace HodgeAtoms

open scoped Classical

/-- If a labelled term is nonzero, its degree equation holds, every index with
zero attached degree lies in the image of the label allocation, and the vertex
correlator is nonzero for some choice of basis indices. The branch table, source,
dual and last factors are arbitrary. -/
theorem bigJFixed_labelledTerm_spec {Γ Centre ν : Type} [AddCommMonoid Γ]
    [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m + 1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (graph : (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)))
    (h : bigJFixed_labelledTerm emb δ src dual last D corr m₀ d₀ j w k graph ≠ 0) :
    emb graph.2.1 + ∑ i, graph.2.2.2.2 i = d₀ ∧
      (∀ i, graph.2.2.2.2 i = 0 → ∃ a, graph.2.2.2.1 a = i) ∧
      ∃ u : Fin (graph.1 + 1) → ν,
        corr (graph.1 + 1) graph.2.1 u (Fin.snoc graph.2.2.1 j) ≠ 0 := by
  obtain ⟨s, e, t, σ, d⟩ := graph
  unfold bigJFixed_labelledTerm at h
  dsimp only at h ⊢
  split_ifs at h with hcond
  · refine ⟨hcond.2, ?_, ?_⟩
    · intro i hi
      by_contra hna
      push Not at hna
      have hfib : (Finset.univ.filter fun a => σ a = i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact hna a ha
      have hsum0 : (∑ u : Fin (s + 1) → ν,
          (∏ a : Fin s, (let L := Finset.univ.filter (fun x => σ x = a)
            let f := L.orderEmbOfFin (show L.card = L.card from rfl)
            if h : L.card = 1 ∧ d a = 0 then
              let a₀ := f ⟨0, by rw [h.1]; decide⟩
              if t a = k a₀ then src (w a₀) (u a.castSucc) else 0
            else if L.card = 0 ∧ d a = 0 then 0
            else
              (-1 : LaurentPolynomial ℂ) ^ (t a + 1) *
                ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) *
                  D L.card (d a) (Fin.snoc (α := fun _ => Fin N) (fun x => w (f x)) l)
                    (fun x => k (f x)) (t a) * dual l (u a.castSucc)))
            * last (u (Fin.last s)) * corr (s + 1) e u (Fin.snoc t j)) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        have hbranch : (let L := Finset.univ.filter (fun x => σ x = i)
            let f := L.orderEmbOfFin (show L.card = L.card from rfl)
            if h : L.card = 1 ∧ d i = 0 then
              let a₀ := f ⟨0, by rw [h.1]; decide⟩
              if t i = k a₀ then src (w a₀) (u i.castSucc) else 0
            else if L.card = 0 ∧ d i = 0 then 0
            else
              (-1 : LaurentPolynomial ℂ) ^ (t i + 1) *
                ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) *
                  D L.card (d i) (Fin.snoc (α := fun _ => Fin N) (fun x => w (f x)) l)
                    (fun x => k (f x)) (t i) * dual l (u i.castSucc)) = 0 := by
          simp [hfib, hi]
        have hprod : (∏ a : Fin s, (let L := Finset.univ.filter (fun x => σ x = a)
            let f := L.orderEmbOfFin (show L.card = L.card from rfl)
            if h : L.card = 1 ∧ d a = 0 then
              let a₀ := f ⟨0, by rw [h.1]; decide⟩
              if t a = k a₀ then src (w a₀) (u a.castSucc) else 0
            else if L.card = 0 ∧ d a = 0 then 0
            else
              (-1 : LaurentPolynomial ℂ) ^ (t a + 1) *
                ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) *
                  D L.card (d a) (Fin.snoc (α := fun _ => Fin N) (fun x => w (f x)) l)
                    (fun x => k (f x)) (t a) * dual l (u a.castSucc))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hbranch
        rw [hprod]
        simp
      rw [hsum0] at h
      simp at h
    · by_contra hcon
      push Not at hcon
      have hsum0 : (∑ u : Fin (s + 1) → ν,
          (∏ a : Fin s, (let L := Finset.univ.filter (fun x => σ x = a)
            let f := L.orderEmbOfFin (show L.card = L.card from rfl)
            if h : L.card = 1 ∧ d a = 0 then
              let a₀ := f ⟨0, by rw [h.1]; decide⟩
              if t a = k a₀ then src (w a₀) (u a.castSucc) else 0
            else if L.card = 0 ∧ d a = 0 then 0
            else
              (-1 : LaurentPolynomial ℂ) ^ (t a + 1) *
                ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) *
                  D L.card (d a) (Fin.snoc (α := fun _ => Fin N) (fun x => w (f x)) l)
                    (fun x => k (f x)) (t a) * dual l (u a.castSucc)))
            * last (u (Fin.last s)) * corr (s + 1) e u (Fin.snoc t j)) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        rw [hcon u]
        simp
      rw [hsum0] at h
      simp at h
  · simp at h

/-- Express the ordered graph contribution by pulling the ambient words and
powers back to each sorted fibre and multiplying the corresponding leg values. -/
theorem bigJFixed_labelledTerm_expansion {Γ Centre ν : Type} [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν]
    {N : ℕ} (emb : Centre →+ Γ) (δ : Fin N → ℕ)
    (src dual : Fin N → ν → LaurentPolynomial ℂ) (last : ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (corr : ∀ s : ℕ, Centre → (Fin s → ν) → (Fin s → ℕ) → LaurentPolynomial ℂ)
    (m₀ : ℕ) (d₀ : Γ) (j : ℕ) (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ)
    (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let inv := ∑ a : Fin m₀, ∑ b : Fin m₀,
      if a < b ∧ σ b < σ a then δ (w a) * δ (w b) else 0
    bigJFixed_labelledTerm emb δ src dual last D corr m₀ d₀ j w k ⟨s,e,t,σ,d⟩ =
    if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀ then
      ((s.factorial : ℂ)⁻¹ * (-1) ^ inv) •
        ∑ u : Fin (s+1) → ν, (∏ i : Fin s, bigJFixed_leg δ src dual D (L i).card
          (d i) (fun a => k (f i a)) (t i) (fun a => w (f i a)) (u i.castSucc)) *
          last (u (Fin.last s)) * corr (s+1) e u (Fin.snoc (α := fun _ => ℕ) t j)
    else 0 := by
  intro L f inv
  simp only [bigJFixed_leg_def]
  rfl

end HodgeAtoms
