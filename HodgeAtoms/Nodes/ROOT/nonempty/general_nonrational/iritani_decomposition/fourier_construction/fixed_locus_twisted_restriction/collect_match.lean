module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.collect_padding

public section
namespace HodgeAtoms
open Finset
open scoped Classical

/-- A slot assignment fixes the branch degrees and uniquely reconstructs the descendant indices when the fibre counts agree. -/
theorem bigJFixed_collect_match {Γ : Type} [Zero Γ] {m s q : ℕ}
    (ix : Fin q → Σ n : ℕ, Γ × (Fin n → ℕ)) (t : Fin s → ℕ)
    (σ : Fin m → Fin s) (h : Fin s → Fin (q+1)) :
    let L := fun i => univ.filter fun a => σ a = i
    let f := fun i => (L i).orderEmbOfFin rfl
    let counts := Fin.snoc (α := fun _ => ℕ) (fun u => (ix u).1) 1
    let legs := Fin.snoc (α := fun _ => Γ) (fun u => (ix u).2.1) 0
    ∃ κ : Fin m → ℕ, ∀ (d : Fin s → Γ) (k : Fin m → ℕ),
      (∀ i, Fin.snoc (α := fun _ => Prop)
        (fun z => ix z = ⟨(L i).card, d i, fun a => k (f i a)⟩)
        ((L i).card = 1 ∧ d i = 0 ∧ ∀ a, σ a = i → k a = t i) (h i)) ↔
      (∀ i, (L i).card = counts (h i)) ∧ d = legs ∘ h ∧ k = κ := by
  intro L f counts legs
  let word (i : Fin s) (u : Fin (q+1)) : Σ n : ℕ, Γ × (Fin n → ℕ) :=
    Fin.snoc (α := fun _ => Σ n : ℕ, Γ × (Fin n → ℕ)) ix ⟨1,0,fun _ => t i⟩ u
  have hw (i : Fin s) (u : Fin (q+1)) :
      ∃ a : Fin (counts u) → ℕ, word i u = ⟨counts u,legs u,a⟩ := by
    have hc : (word i u).1 = counts u := by
      cases u using Fin.lastCases <;> simp [word,counts]
    have hl : (word i u).2.1 = legs u := by
      unfold word legs
      cases u using Fin.lastCases <;> first | rw [Fin.snoc_last, Fin.snoc_last] | rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [← hc, ← hl]
    exact ⟨(word i u).2.2,rfl⟩
  choose a ha using hw
  have localEq (i : Fin s) (u : Fin (q+1)) (b : Γ) (k : Fin m → ℕ) :
      Fin.snoc (α := fun _ => Prop)
        (fun z => ix z = ⟨(L i).card, b, fun a => k (f i a)⟩)
        ((L i).card = 1 ∧ b = 0 ∧ ∀ x, σ x = i → k x = t i) u ↔
      word i u = ⟨(L i).card,b,fun x => k (f i x)⟩ := by
    cases u using Fin.lastCases with
    | cast u => simp [word]
    | last =>
      simp only [word, Fin.snoc_last]
      constructor
      · rintro ⟨hc,rfl,hk⟩
        have hfun : (fun x => k (f i x)) = fun _ => t i :=
          funext fun x => hk _ (mem_filter.mp ((L i).orderEmbOfFin_mem rfl x)).2
        rw [hfun]
        exact congrArg (fun n => (⟨n,0,fun _ => t i⟩ : Σ n : ℕ, Γ × (Fin n → ℕ))) hc.symm
      · intro he
        have hc := congrArg Sigma.fst he
        refine ⟨hc.symm, (congrArg (fun p => p.2.1) he).symm, ?_⟩
        intro x hx
        obtain ⟨u,rfl⟩ : x ∈ Set.range (f i) := by
          rw [show Set.range (f i) = (L i : Set (Fin m)) from (L i).range_orderEmbOfFin rfl]
          exact mem_filter.mpr ⟨mem_univ _,hx⟩
        have hh := congrArg (fun p : Σ n : ℕ, Γ × (Fin n → ℕ) => ∀ y, p.2.2 y = t i) he
        exact (hh.mp fun _ => rfl) u
  let pick (i : Fin s) (x : Fin (L i).card) :=
    if hi : (L i).card = counts (h i) then a i (h i) (Fin.cast hi x) else 0
  let κ (x : Fin m) := pick (σ x) (((L (σ x)).orderIsoOfFin rfl).symm
    ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have hκ (i : Fin s) (x : Fin (L i).card) : κ (f i x) = pick i x := by
    have hx := (mem_filter.mp ((L i).orderEmbOfFin_mem rfl x)).2
    unfold κ
    have aux (j : Fin s) (hj : σ (f i x) = j) :
        pick j (((L j).orderIsoOfFin rfl).symm ⟨f i x,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) = pick i x := by
      have : j = i := hj.symm.trans hx
      subst this
      exact congrArg (pick j) (((L j).orderIsoOfFin rfl).symm_apply_apply x)
    exact aux _ rfl
  refine ⟨κ,fun d k => ?_⟩
  simp_rw [localEq, ha]
  have hid (i : Fin s) (hc : (L i).card = counts (h i)) :
      (⟨counts (h i), legs (h i), a i (h i)⟩ : Σ n : ℕ, Γ × (Fin n → ℕ)) =
        ⟨(L i).card, legs (h i), fun x => κ (f i x)⟩ := by
    simp only [hκ, pick, dite_eq_left hc]
    exact (show ∀ (n : ℕ) (hn : (L i).card = n) (b : Fin n → ℕ),
      (⟨n,legs (h i),b⟩ : Σ n : ℕ, Γ × (Fin n → ℕ)) =
        ⟨(L i).card,legs (h i),fun x => b (Fin.cast hn x)⟩ from
      fun n hn => by subst n; intro b; rfl) _ hc _
  constructor
  · intro hh
    have hc (i : Fin s) : (L i).card = counts (h i) := (congrArg Sigma.fst (hh i)).symm
    have hd : d = legs ∘ h := funext fun i => (congrArg (fun p => p.2.1) (hh i)).symm
    refine ⟨hc,hd,?_⟩
    funext x
    obtain ⟨i,y,rfl⟩ : ∃ i, ∃ y, f i y = x := by
      refine ⟨σ x,?_⟩
      change x ∈ Set.range (f (σ x))
      rw [show Set.range (f (σ x)) = (L (σ x) : Set (Fin m)) from (L (σ x)).range_orderEmbOfFin rfl]
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact congrFun (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj ((hh i).symm.trans (hid i (hc i)))).2)) y
  · rintro ⟨hc,rfl,rfl⟩ i
    exact hid i (hc i)

end HodgeAtoms
