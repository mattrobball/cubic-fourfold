module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.collect_padding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.collect_reindex

public section
namespace HodgeAtoms
open Finset
open scoped Classical

/-- Collect finite graph sums over descendant words into weighted vertex allocations. -/
theorem bigJFixed_collect_finite {Γ Centre ν T : Type}
    [AddCommMonoid Γ] [AddCommMonoid Centre] [Fintype ν] [AddCommMonoid T]
    {m q : ℕ} (ix : Fin q → Σ n : ℕ, Γ × (Fin n → ℕ))
    (d₀ : Γ) (j : ℕ) (emb : Centre → Γ)
    (W : Finset (Σ n : ℕ, Γ × (Fin n → ℕ))) (entry : (Σ n : ℕ, Γ × (Fin n → ℕ)) → T)
    (hW : ∀ k : Fin m → ℕ, ⟨m,d₀,k⟩ ∉ W → entry ⟨m,d₀,k⟩ = 0)
    (R : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ))
    (hR : ∀ v ∈ R, (v.2.1 ≠ 0 ∨ 3 ≤ v.1+1) ∧ v.2.2.2.2 = j)
    (target : ∀ v : (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ), (Fin v.1 → Fin (q+1)) → T)
    (hout : ∀ v, ((v.2.1 ≠ 0 ∨ 3 ≤ v.1+1) ∧ v.2.2.2.2 = j) → v ∉ R → ∀ h, target v h = 0)
    (L : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m → Fin s) × (Fin s → Γ)))
    (value : (Fin m → ℕ) → (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m → Fin s) × (Fin s → Γ)) → T)
    (hentry : ∀ k, entry ⟨m,d₀,k⟩ = ∑ g ∈ L, value k g)
    (hoff : ∀ k g, g ∉ L → value k g = 0)
    (term : ∀ v : (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ), (Fin v.1 → Fin (q+1)) → T) :
    let counts := Fin.snoc (α := fun _ => ℕ) (fun u => (ix u).1) 1
    let legs := Fin.snoc (α := fun _ => Γ) (fun u => (ix u).2.1) 0
    (∀ v h, ∑ i, counts (h i) = m →
      #{σ : Fin m → Fin v.1 | ∀ i, #{a | σ a = i} = counts (h i)} • term v h = target v h) →
    (∀ (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m → Fin s) (d : Fin s → Γ) (k : Fin m → ℕ),
      let A := fun i => univ.filter fun a => σ a = i
      let f := fun i => (A i).orderEmbOfFin rfl
      value k ⟨s,e,t,σ,d⟩ = if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀ then
        ∑ r : ν, ∑ h : Fin s → Fin (q+1),
          if ∀ i, Fin.snoc (α := fun _ => Prop)
            (fun z => ix z = ⟨(A i).card, d i, fun a => k (f i a)⟩)
            ((A i).card = 1 ∧ d i = 0 ∧ ∀ a, σ a = i → k a = t i) (h i)
          then term ⟨s,e,t,r,j⟩ h else 0 else 0) →
    (∑ x ∈ W, if (x.1,x.2.1) = (m,d₀) then entry x else 0) =
      ∑ v ∈ R, ∑ h : Fin v.1 → Fin (q+1),
        if ((∑ i, counts (h i)), emb v.2.1 + ∑ i, legs (h i)) = (m,d₀) then target v h else 0 := by
  intro counts legs hterm hgraph
  let Graph := Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m → Fin s) × (Fin s → Γ)
  obtain ⟨R',L',hRR,hLL,hLv,hRv⟩ := bigJFixed_collect_padding ix counts j R L
  have hl {s : ℕ} (h : Fin s → Fin (q+1)) : bigJFixed_collect_legDeg ix h = legs ∘ h := by
    funext i
    unfold bigJFixed_collect_legDeg
    simp only [Function.comp_apply, legs]
    generalize h i = u
    cases u using Fin.lastCases <;> simp
  choose κ hκ using fun (g : Graph) (h : Fin g.1 → Fin (q+1)) =>
    bigJFixed_collect_match ix g.2.2.1 g.2.2.2.1 h
  let inc : (Fin m → ℕ) → (Σ n : ℕ, Γ × (Fin n → ℕ)) := fun k => ⟨m,d₀,k⟩
  have hinj : Function.Injective inc := by
    intro a b h
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)
  let K := W.preimage inc hinj.injOn ∪ L'.biUnion (fun g => univ.image (κ g))
  trans ∑ g ∈ L', ∑ k ∈ K, value k g
  · rw [sum_comm (s := L'), ← sum_filter]
    trans ∑ k ∈ W.preimage inc hinj.injOn, entry (inc k)
    · symm
      refine sum_bij (fun k _ => inc k) (fun k hk => mem_filter.mpr ⟨mem_preimage.mp hk,rfl⟩)
        (fun _ _ _ _ he => hinj he) ?_ (fun _ _ => rfl)
      rintro ⟨n,d,k⟩ hx
      obtain ⟨hw,he⟩ := mem_filter.mp hx
      change (n,d) = (m,d₀) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨k,mem_preimage.mpr hw,rfl⟩
    trans ∑ k ∈ K, entry (inc k)
    · exact sum_subset subset_union_left fun k _ hk => hW k (fun hw => hk (mem_preimage.mpr hw))
    exact sum_congr rfl fun k _ => (hentry k).trans (sum_subset hLL fun g _ hg => hoff k g hg)
  refine Eq.trans ?_ ((bigJFixed_collect_reindex d₀ j emb counts legs L' R' hLv
    (by intro v hv h σ hs; rw [← hl]; exact hRv v hv h σ hs) term).trans ?_)
  · refine sum_congr rfl ?_
    rintro ⟨s,e,t,σ,d⟩ hg
    simp only [hgraph]
    by_cases hs : (e ≠ 0 ∨ 3 ≤ s + 1) ∧ emb e + ∑ i, d i = d₀
    · simp only [ite_eq_left hs]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      let graph : Graph := ⟨s,e,t,σ,d⟩
      have hm := hκ graph h d
      have hkin : κ graph h ∈ K := mem_union_right _ (mem_biUnion.mpr
        ⟨graph,hg,mem_image.mpr ⟨h,mem_univ _,rfl⟩⟩)
      rw [sum_eq_single_of_mem _ hkin]
      · apply if_congr _ rfl rfl
        exact (hm _).trans (and_congr_right fun _ => and_iff_left rfl)
      · intro k _ hne
        exact ite_eq_right fun hu => hne ((hm k).mp hu).2.2
    · simp only [ite_eq_right hs, sum_const_zero]
  · symm
    trans ∑ v ∈ R, if (v.2.1 ≠ 0 ∨ 3 ≤ v.1+1) ∧ v.2.2.2.2 = j then
      ∑ h : Fin v.1 → Fin (q+1),
        if ((∑ i, counts (h i)), emb v.2.1 + ∑ i, legs (h i)) = (m,d₀) then
          #{σ : Fin m → Fin v.1 | ∀ i, #{a | σ a = i} = counts (h i)} • term v h else 0
      else 0
    · refine sum_congr rfl fun v hv => ?_
      rw [ite_eq_left (hR v hv)]
      refine sum_congr rfl fun h _ => ?_
      split
      · next he => exact (hterm v h (Prod.mk.inj he).1).symm
      · rfl
    refine sum_subset hRR fun v _ hv => ?_
    split
    · next hs =>
        refine sum_eq_zero fun h _ => ?_
        split
        · next he => exact (hterm v h (Prod.mk.inj he).1).trans (hout v hs hv h)
        · rfl
    · rfl

end HodgeAtoms
