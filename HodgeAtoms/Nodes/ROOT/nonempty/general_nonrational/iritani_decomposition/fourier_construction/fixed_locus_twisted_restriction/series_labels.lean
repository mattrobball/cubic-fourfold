module
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Basic
public section
namespace HodgeAtoms.Stack

/-- Return the surviving labels and their two attached values to the
original order after the arms have been glued backwards. -/
theorem bigJFixed_series_labels {n m h : ℕ} {A B : Type*}
    (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (k : Fin n → ℕ) (ord : ∀ j, Fin (k j) → Fin h)
    (L : Fin (m+1) → A) (R : Fin (m+1) → B)
    (E : ∀ j, Fin (k j + 1) → A) (r : ∀ j, Fin (k j + 1) → B)
    (P : Fin (h+1) → A → B → Prop) :
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let M := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k (Fin.revPerm j) + 1)
    let L' := Fin.cons (α := fun i => Fin (M i) → A) L (fun j => E (Fin.revPerm j))
    let R' := Fin.cons (α := fun i => Fin (M i) → B) R (fun j => r (Fin.revPerm j))
    ∀ (part : Fin (h+1) → Fin (n+1)) (lab : ∀ a, Fin (M (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (M j))
    code (Fin.last h) = ⟨0,Fin.last m⟩ →
    (∀ a : Fin h, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) →
    (∀ j (a : Fin (k (Fin.revPerm j))), code (ord (Fin.revPerm j) a).castSucc = ⟨j.succ,a.castSucc⟩) →
    (∀ j, P j (L' (part j) (lab j)) (R' (part j) (lab j))) →
    let L₀ := Fin.cons (α := fun i => Fin (N i) → A) L E
    let R₀ := Fin.cons (α := fun i => Fin (N i) → B) R r
    ∃ (part : Fin (h+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)), code (ord j a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    (∀ j, P j (L₀ (part j) (lab j)) (R₀ (part j) (lab j))) := by
  intro N M L' R' part lab code last free arm surv L₀ R₀
  let f : ∀ i, Fin (M i) → Σ j, Fin (N j) :=
    Fin.cases (fun a => ⟨0,a⟩) (fun j a => ⟨(Fin.revPerm j).succ,a⟩)
  let g := fun z : Σ i, Fin (M i) => f z.1 z.2
  refine ⟨fun a => (g (code a)).1,fun a => (g (code a)).2,
    congrArg g last,fun a ha => congrArg g (free a ha),?_,?_⟩
  · intro j
    obtain ⟨l,rfl⟩ := Fin.revPerm.surjective j
    exact fun a => congrArg g (arm l a)
  · intro j
    have aux (i) (a : Fin (M i)) : P j (L' i a) (R' i a) →
        P j (L₀ (f i a).1 (f i a).2) (R₀ (f i a).1 (f i a).2) := by
      cases i using Fin.cases <;> exact fun q => q
    exact aux _ _ (surv j)

end HodgeAtoms.Stack
