module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sigma.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public section
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Slot fibres, enumerated in the order used by the descendant words,
index all retained markings of the ordered star. -/
theorem bigJFixed_tower_marks {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    ∃ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ j, Fin (N (part j))),
    let f := fun j => (⟨part j,lab j⟩ : Σ i, Fin (N i))
    Function.Injective f ∧
    (∀ a j, f a ≠ ⟨0,(u j).castSucc⟩) ∧
    (∀ a (j : Fin n), f a ≠ ⟨j.succ,Fin.last (k j)⟩) ∧
    (∀ i (y : Fin (N i)), (∃ a, (⟨i,y⟩ : Σ l, Fin (N l)) = f a) ∨
      (∃ j, (⟨i,y⟩ : Σ l, Fin (N l)) = ⟨0,(u j).castSucc⟩) ∨
      ∃ j : Fin n, (⟨i,y⟩ : Σ l, Fin (N l)) = ⟨j.succ,Fin.last (k j)⟩) ∧
    f (Fin.last m) = ⟨0,Fin.last s⟩ ∧
    (∀ a : Fin m, σ a ∉ Set.range u → f a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    ∀ j (a : Fin (k j)), f ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩ := by
  intro L k N free
  let J := Σ i, Fin (N i)
  let p := fun j => (L (u j)).orderEmbOfFin rfl
  have hp (j a) : σ (p j a) = u j := (Finset.mem_filter.mp
    ((L (u j)).orderEmbOfFin_mem rfl a)).2
  have ex (a : Fin m) : ∃ z : J, (σ a ∉ Set.range u ∧ z = ⟨0,(σ a).castSucc⟩) ∨
      ∃ (j : Fin n) (b : Fin (k j)), a = p j b ∧ z = ⟨j.succ,b.castSucc⟩ := by
    by_cases h : σ a ∈ Set.range u
    · obtain ⟨j,hj⟩ := h
      have ha : a ∈ Set.range (p j) := by
        rw [show p j = (L (u j)).orderEmbOfFin rfl from rfl,Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
      obtain ⟨b,rfl⟩ := ha
      exact ⟨_,.inr ⟨j,b,rfl,rfl⟩⟩
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
  choose g hg using ex
  let f : Fin (m+1) → J := Fin.lastCases ⟨0,Fin.last s⟩ g
  have last : f (Fin.last m) = ⟨0,Fin.last s⟩ := by simp [f]
  have left (a : Fin m) (h : σ a ∉ Set.range u) :
      f a.castSucc = ⟨0,(σ a).castSucc⟩ := by
    simp only [f,Fin.lastCases_castSucc]
    rcases hg a with ha|⟨j,b,rfl,_⟩
    · exact ha.2
    · exact (h ⟨j,(hp j b).symm⟩).elim
  have right (j) (a : Fin (k j)) : f (p j a).castSucc = ⟨j.succ,a.castSucc⟩ := by
    simp only [f,Fin.lastCases_castSucc]
    rcases hg (p j a) with ha|⟨l,b,e,hb⟩
    · exact (ha.1 ⟨j,(hp j a).symm⟩).elim
    have eq := u.injective ((hp j a).symm.trans ((congrArg σ e).trans (hp l b)))
    subst l
    obtain rfl := (p j).injective e
    exact hb
  have casesF (a : Fin (m+1)) : a = Fin.last m ∨
      (∃ b : Fin m, a = b.castSucc ∧ σ b ∉ Set.range u) ∨
      ∃ j b, a = (p j b).castSucc := by
    cases a using Fin.lastCases with
    | last => exact .inl rfl
    | cast a =>
      rcases hg a with ha|⟨j,b,rfl,_⟩
      · exact .inr (.inl ⟨a,rfl,ha.1⟩)
      · exact .inr (.inr ⟨j,b,rfl⟩)
  have nz (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero _)
  have nl (x : Fin s) : Fin.last s ≠ x.castSucc := Ne.symm (Fin.castSucc_ne_last _)
  have eqJ (i h : Fin (n+1)) (x : Fin (N i)) (y : Fin (N h)) :
      (⟨i,x⟩ : J) = ⟨h,y⟩ ↔ i = h ∧ HEq x y := Sigma.mk.inj_iff
  refine ⟨fun a => (f a).1,fun a => (f a).2,?_,?_,?_,?_,last,left,right⟩
  · intro a b
    change f a = f b → _
    rcases casesF a with rfl|⟨x,rfl,hx⟩|⟨i,x,rfl⟩ <;>
      rcases casesF b with rfl|⟨y,rfl,hy⟩|⟨j,y,rfl⟩ <;>
      simp [*]
    · intro e
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (free (σ x) hx)
      have hxw : x = w := Finset.mem_singleton.mp (hw ▸
        (show x ∈ L (σ x) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))
      have hyw : y = w := Finset.mem_singleton.mp (hw ▸
        (show y ∈ L (σ x) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩))
      exact hxw.trans hyw.symm
    · intro e h
      subst j
      exact congrArg (p i) (Fin.castSucc_injective _ (eq_of_heq h))
  · intro a j
    change f a ≠ _
    rcases casesF a with rfl|⟨x,rfl,hx⟩|⟨i,x,rfl⟩ <;> simp [*]
    exact fun e => hx ⟨j,e.symm⟩
  · intro a j
    change f a ≠ _
    rcases casesF a with rfl|⟨x,rfl,hx⟩|⟨i,x,rfl⟩ <;> simp [*]
    intro e h
    subst j
    exact Fin.castSucc_ne_last x (eq_of_heq h)
  · intro i y
    cases i using Fin.cases with
    | zero =>
      change Fin (s+1) at y
      cases y using Fin.lastCases with
      | last => exact .inl ⟨_,last.symm⟩
      | cast y =>
        by_cases hy : y ∈ Set.range u
        · obtain ⟨j,rfl⟩ := hy
          exact .inr (.inl ⟨j,rfl⟩)
        obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (free y hy)
        have h : σ z = y := (Finset.mem_filter.mp (show z ∈ L y by rw [hz];simp)).2
        exact .inl ⟨z.castSucc,by rw [← h] at hy ⊢; exact (left z hy).symm⟩
    | succ j =>
      change Fin (k j+1) at y
      cases y using Fin.lastCases with
      | last => exact .inr (.inr ⟨j,rfl⟩)
      | cast y => exact .inl ⟨_,(right j y).symm⟩
end HodgeAtoms
