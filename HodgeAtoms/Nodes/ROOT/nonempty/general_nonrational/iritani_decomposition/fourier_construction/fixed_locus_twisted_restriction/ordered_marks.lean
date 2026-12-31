module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public section
namespace HodgeAtoms
/-- Enumerate the surviving marks of an ordered central component with attached arms. -/
theorem bigJFixed_ordered_marks {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    ∃ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    c (Fin.last m) = ⟨0,Fin.last s⟩ ∧
    (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    Function.Injective c ∧
    (∀ a w, c a ≠ ⟨0,(u w).castSucc⟩) ∧
    (∀ a (w : Fin n), c a ≠ ⟨w.succ,Fin.last (k w)⟩) ∧
    (∀ l (y : Fin (N l)), (∃ a, (⟨l,y⟩ : Σ l, Fin (N l)) = c a) ∨
      (∃ w, (⟨l,y⟩ : Σ l, Fin (N l)) = ⟨0,(u w).castSucc⟩) ∨
      ∃ w : Fin n, (⟨l,y⟩ : Σ l, Fin (N l)) = ⟨w.succ,Fin.last (k w)⟩) := by
  classical
  intro L k N free
  let f := fun j => (L (u j)).orderEmbOfFin rfl
  have hf (j) (a : Fin (k j)) : σ (f j a) = u j :=
    (Finset.mem_filter.mp ((L (u j)).orderEmbOfFin_mem rfl a)).2
  have cover (a : Fin m) : σ a ∉ Set.range u ∨ ∃ j b, f j b = a := by
    by_cases h : σ a ∈ Set.range u
    · obtain ⟨j,hj⟩ := h
      right
      refine ⟨j,?_⟩
      change a ∈ Set.range (f j)
      rw [show Set.range (f j) = (L (u j) : Set (Fin m)) from (L (u j)).range_orderEmbOfFin rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
    · exact .inl h
  have pick (a : Fin m) : ∃ y : Σ j, Fin (N j),
      (σ a ∉ Set.range u → y = ⟨0,(σ a).castSucc⟩) ∧
      ∀ j b, f j b = a → y = ⟨j.succ,b.castSucc⟩ := by
    rcases cover a with h|⟨j,b,rfl⟩
    · exact ⟨_,fun _ => rfl,fun j b e => (h ⟨j,(hf j b).symm.trans (congrArg σ e)⟩).elim⟩
    · refine ⟨⟨j.succ,b.castSucc⟩,fun h => (h ⟨j,(hf j b).symm⟩).elim,?_⟩
      intro i a e
      obtain rfl := u.injective ((hf i a).symm.trans ((congrArg σ e).trans (hf j b)))
      rw [(f i).injective e]
  choose p hp using pick
  let c : Fin (m+1) → Σ j, Fin (N j) := Fin.lastCases ⟨0,Fin.last s⟩ p
  have last : c (Fin.last m) = ⟨0,Fin.last s⟩ := by simp [c]
  have mid (a : Fin m) (h : σ a ∉ Set.range u) : c a.castSucc = ⟨0,(σ a).castSucc⟩ := by
    simpa [c] using (hp a).1 h
  have arm (j) (a : Fin (k j)) : c (f j a).castSucc = ⟨j.succ,a.castSucc⟩ := by
    simpa [c] using (hp _).2 j a rfl
  have cases' (a : Fin (m+1)) : a = Fin.last m ∨
      (∃ b : Fin m, σ b ∉ Set.range u ∧ a = b.castSucc) ∨
      (∃ j b, a = (f j b).castSucc) := by
    induction a using Fin.lastCases with
    | last => exact .inl rfl
    | cast a =>
      rcases cover a with h|⟨j,b,rfl⟩
      · exact .inr (.inl ⟨a,h,rfl⟩)
      · exact .inr (.inr ⟨j,b,rfl⟩)
  refine ⟨fun a => (c a).1,fun a => (c a).2,last,mid,arm,?_,?_,?_,?_⟩
  · intro a b
    change c a = c b → a = b
    rcases cases' a with rfl|⟨a,ha,rfl⟩|⟨j,a,rfl⟩ <;>
      rcases cases' b with rfl|⟨b,hb,rfl⟩|⟨l,b,rfl⟩ <;>
      simp [*] <;>
      intro h <;> obtain ⟨h₁,h₂⟩ := Sigma.mk.inj h <;> (try simp at h₁) <;> try exact (Fin.succ_ne_zero _ h₁.symm).elim
    · exact (Fin.castSucc_ne_last _ (eq_of_heq h₂.symm)).elim
    · exact (Fin.castSucc_ne_last _ (eq_of_heq h₂)).elim
    · have heq := Fin.castSucc_injective _ (eq_of_heq h₂)
      obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (free _ ha)
      have he (v) (hv : σ v = σ a) : v = t :=
        Finset.mem_singleton.mp (ht ▸ (show v ∈ L (σ a) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
      exact (he a rfl).trans (he b heq.symm).symm
    · subst l
      rw [Fin.castSucc_injective _ (eq_of_heq h₂)]
  · intro a w
    change c a ≠ _
    rcases cases' a with rfl|⟨a,ha,rfl⟩|⟨j,a,rfl⟩ <;> simp [*] <;>
      intro h <;> obtain ⟨h₁,h₂⟩ := Sigma.mk.inj h <;> simp at h₁
    · exact Fin.castSucc_ne_last _ (eq_of_heq h₂.symm)
    · exact ha ⟨w,Fin.castSucc_injective _ (eq_of_heq h₂.symm)⟩
  · intro a w
    change c a ≠ _
    rcases cases' a with rfl|⟨a,ha,rfl⟩|⟨j,a,rfl⟩ <;> simp [*] <;>
      intro h <;> obtain ⟨h₁,h₂⟩ := Sigma.mk.inj h <;> (try simp at h₁) <;> try exact (Fin.succ_ne_zero _ h₁.symm).elim
    subst w
    exact Fin.castSucc_ne_last a (eq_of_heq h₂)
  · intro l
    induction l using Fin.cases with
    | zero =>
      intro y
      induction y using Fin.lastCases with
      | last => exact .inl ⟨_,last.symm⟩
      | cast i =>
        by_cases h : i ∈ Set.range u
        · obtain ⟨j,rfl⟩ := h
          exact .inr (.inl ⟨j,rfl⟩)
        obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (L i).card by rw [free i h]; decide)
        obtain rfl := (Finset.mem_filter.mp ha).2
        exact .inl ⟨_,(mid a h).symm⟩
    | succ j =>
      intro y
      induction y using Fin.lastCases with
      | last => exact .inr (.inr ⟨j,rfl⟩)
      | cast a => exact .inl ⟨_,(arm j a).symm⟩
end HodgeAtoms
