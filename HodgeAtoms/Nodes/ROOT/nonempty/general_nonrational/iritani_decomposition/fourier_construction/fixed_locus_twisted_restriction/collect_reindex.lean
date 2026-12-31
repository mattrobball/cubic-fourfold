module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.collect_match

public section
namespace HodgeAtoms
open Finset
open scoped Classical

/-- Reindex matching graphs as labelled vertices and allocations with the prescribed fibre counts. -/
theorem bigJFixed_collect_reindex {Γ Centre ν T : Type}
    [AddCommMonoid Γ] [Zero Centre] [Fintype ν] [AddCommMonoid T]
    {m q : ℕ} (d₀ : Γ) (j : ℕ) (emb : Centre → Γ)
    (counts : Fin (q+1) → ℕ) (legs : Fin (q+1) → Γ)
    (L : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m → Fin s) × (Fin s → Γ)))
    (R : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ))
    (hL : ∀ g ∈ L, ∀ r : ν, ⟨g.1,g.2.1,g.2.2.1,r,j⟩ ∈ R)
    (hR : ∀ v ∈ R, ∀ (h : Fin v.1 → Fin (q+1)) (σ : Fin m → Fin v.1),
      (∀ l, #{a | σ a = l} = counts (h l)) → ⟨v.1,v.2.1,v.2.2.1,σ,legs ∘ h⟩ ∈ L)
    (term : ∀ v : (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ), (Fin v.1 → Fin (q+1)) → T) :
    (∑ g ∈ L, if (g.2.1 ≠ 0 ∨ 3 ≤ g.1 + 1) ∧ emb g.2.1 + ∑ i, g.2.2.2.2 i = d₀ then
      ∑ r : ν, ∑ h : Fin g.1 → Fin (q+1),
        if (∀ i, #{a | g.2.2.2.1 a = i} = counts (h i)) ∧ g.2.2.2.2 = legs ∘ h
        then term ⟨g.1,g.2.1,g.2.2.1,r,j⟩ h else 0 else 0) =
    ∑ v ∈ R, if (v.2.1 ≠ 0 ∨ 3 ≤ v.1 + 1) ∧ v.2.2.2.2 = j then
      ∑ h : Fin v.1 → Fin (q+1),
        if ((∑ i, counts (h i)), emb v.2.1 + ∑ i, legs (h i)) = (m,d₀) then
          #{σ : Fin m → Fin v.1 | ∀ i, #{a | σ a = i} = counts (h i)} • term v h else 0
    else 0 := by
  classical
  let Graph := Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m → Fin s) × (Fin s → Γ)
  let Vertex := Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ
  let lh (g : Graph) := (univ : Finset (ν × (Fin g.1 → Fin (q+1)))).filter fun z =>
    ((g.2.1 ≠ 0 ∨ 3 ≤ g.1 + 1) ∧ emb g.2.1 + ∑ i, g.2.2.2.2 i = d₀) ∧
    (∀ i, #{a | g.2.2.2.1 a = i} = counts (z.2 i)) ∧ g.2.2.2.2 = legs ∘ z.2
  let rh (v : Vertex) := (univ : Finset ((Fin v.1 → Fin (q+1)) × (Fin m → Fin v.1))).filter fun z =>
    ((v.2.1 ≠ 0 ∨ 3 ≤ v.1 + 1) ∧ v.2.2.2.2 = j) ∧
    ((∑ i, counts (z.1 i)), emb v.2.1 + ∑ i, legs (z.1 i)) = (m,d₀) ∧
    ∀ i, #{a | z.2 a = i} = counts (z.1 i)
  let I := Σ g : Graph, ν × (Fin g.1 → Fin (q+1))
  let J := Σ v : Vertex, (Fin v.1 → Fin (q+1)) × (Fin m → Fin v.1)
  let toV : I → J := fun ⟨⟨s,e,t,σ,_⟩,r,h⟩ => ⟨⟨s,e,t,r,j⟩,h,σ⟩
  let toG : J → I := fun ⟨⟨s,e,t,r,_⟩,h,σ⟩ => ⟨⟨s,e,t,σ,legs ∘ h⟩,r,h⟩
  let val (y : J) := term y.1 y.2.1
  trans ∑ x ∈ L.sigma lh, val (toV x)
  · rw [sum_sigma]
    refine sum_congr rfl fun g _ => ?_
    unfold lh
    rw [sum_filter, Fintype.sum_prod_type]
    by_cases hg : (g.2.1 ≠ 0 ∨ 3 ≤ g.1 + 1) ∧ emb g.2.1 + ∑ i, g.2.2.2.2 i = d₀
    · simp only [hg, ite_true, true_and]; rfl
    · simp only [hg, false_and, ite_false, sum_const_zero]
  trans ∑ y ∈ R.sigma rh, val y
  · refine sum_bij' (fun x _ => toV x) (fun y _ => toG y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨s,e,t,σ,d⟩,r,h⟩ hx
      change Fin s → Fin (q+1) at h
      obtain ⟨hg,hx⟩ := mem_sigma.mp hx
      obtain ⟨_,⟨hs,hd⟩,hc,he⟩ := mem_filter.mp hx
      change d = legs ∘ h at he
      subst d
      refine mem_sigma.mpr ⟨hL _ hg r,mem_filter.mpr ⟨mem_univ _,⟨hs,rfl⟩,Prod.ext ?_ hd,hc⟩⟩
      change ∑ i, counts (h i) = m
      exact (sum_congr rfl fun i _ => (hc i).symm).trans
        ((card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := σ)
          (fun _ _ => mem_univ _)).symm.trans (card_fin m))
    · rintro ⟨⟨s,e,t,r,n⟩,h,σ⟩ hy
      obtain ⟨hv,hy⟩ := mem_sigma.mp hy
      obtain ⟨_,⟨hs,_⟩,hd,hc⟩ := mem_filter.mp hy
      exact mem_sigma.mpr ⟨hR _ hv h σ hc,mem_filter.mpr
        ⟨mem_univ _,⟨hs,congrArg Prod.snd hd⟩,hc,rfl⟩⟩
    · rintro ⟨⟨s,e,t,σ,d⟩,r,h⟩ hx
      change Fin s → Fin (q+1) at h
      have he : d = legs ∘ h := (mem_filter.mp (mem_sigma.mp hx).2).2.2.2
      subst d
      rfl
    · rintro ⟨⟨s,e,t,r,n⟩,h,σ⟩ hy
      have he : n = j := (mem_filter.mp (mem_sigma.mp hy).2).2.1.2
      subst n
      rfl
  rw [sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  unfold rh
  rw [sum_filter, Fintype.sum_prod_type]
  by_cases hv : (v.2.1 ≠ 0 ∨ 3 ≤ v.1 + 1) ∧ v.2.2.2.2 = j
  · simp only [hv, true_and, ite_true]
    refine sum_congr rfl fun h _ => ?_
    by_cases hh : ((∑ i, counts (h i)), emb v.2.1 + ∑ i, legs (h i)) = (m,d₀)
    · simp only [hh, true_and, ite_true]
      rw [← sum_filter]
      simp only [val, sum_const]
    · simp only [hh, false_and, ite_false, sum_const_zero]
  · simp only [hv, false_and, ite_false, sum_const_zero]

end HodgeAtoms
