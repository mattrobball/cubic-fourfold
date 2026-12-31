module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.List.Nodup

public section

/-- Two mapped list products in a monoid agree when the functions are trivial on the respective
list differences, agree on the common entries, and all relevant factors commute. -/
theorem List.prod_map_congr_of_eq_on_inter_comm
    {ι M : Type*} [Monoid M] {l₁ l₂ : List ι} {f g : ι → M}
    (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (h₁ : ∀ a ∈ l₁, a ∉ l₂ → f a = 1)
    (h₂ : ∀ a ∈ l₂, a ∉ l₁ → g a = 1)
    (h : ∀ a ∈ l₁, a ∈ l₂ → f a = g a)
    (hc : ∀ a ∈ l₁, ∀ b ∈ l₂, Commute (f a) (g b)) :
    (l₁.map f).prod = (l₂.map g).prod := by
  classical
  have prod_filter : ∀ (l : List ι) (F : ι → M) (p : ι → Bool),
      (∀ a ∈ l, p a = false → F a = 1) →
      (l.map F).prod = ((l.filter p).map F).prod := by
    intro l F p hF
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons] at hF
      cases hp : p a
      · have hfa : F a = 1 := hF a (Or.inl rfl) hp
        have ih' := ih (fun x hx hpx => hF x (Or.inr hx) hpx)
        simp [List.filter_cons, hp, hfa, ih']
      · have ih' := ih (fun x hx hpx => hF x (Or.inr hx) hpx)
        simp [List.filter_cons, hp, ih']
  let p₁ : ι → Bool := fun a => decide (a ∈ l₂)
  let p₂ : ι → Bool := fun a => decide (a ∈ l₁)
  let l₁' := l₁.filter p₁
  let l₂' := l₂.filter p₂
  have hf1 : (l₁.map f).prod = (l₁'.map f).prod := by
    apply prod_filter l₁ f p₁
    intro a ha hpa
    have hnot : a ∉ l₂ := by simpa [p₁] using hpa
    exact h₁ a ha hnot
  have hg2 : (l₂.map g).prod = (l₂'.map g).prod := by
    apply prod_filter l₂ g p₂
    intro a ha hpa
    have hnot : a ∉ l₁ := by simpa [p₂] using hpa
    exact h₂ a ha hnot
  have hfg : l₁'.map f = l₁'.map g := by
    apply List.map_congr_left
    intro a ha
    have ha' : a ∈ l₁ ∧ a ∈ l₂ := by simpa [l₁', p₁] using ha
    exact h a ha'.1 ha'.2
  have hnod₁ : l₁'.Nodup := hl₁.filter _
  have hnod₂ : l₂'.Nodup := hl₂.filter _
  have hperm : l₁'.Perm l₂' := by
    rw [List.perm_ext_iff_of_nodup hnod₁ hnod₂]
    intro a
    simp only [l₁', l₂', List.mem_filter, p₁, p₂, decide_eq_true_eq]
    exact and_comm
  have hpair : (l₁'.map g).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have ha' : a ∈ l₁ ∧ a ∈ l₂ := by simpa [l₁', p₁] using ha
    have hb' : b ∈ l₁ ∧ b ∈ l₂ := by simpa [l₁', p₁] using hb
    have hga : g a = f a := (h a ha'.1 ha'.2).symm
    rw [hga]
    exact hc a ha'.1 b hb'.2
  have hprod := List.Perm.prod_eq' (hperm.map g) hpair
  calc
    (l₁.map f).prod = (l₁'.map f).prod := hf1
    _ = (l₁'.map g).prod := by rw [hfg]
    _ = (l₂'.map g).prod := hprod
    _ = (l₂.map g).prod := hg2.symm

end
