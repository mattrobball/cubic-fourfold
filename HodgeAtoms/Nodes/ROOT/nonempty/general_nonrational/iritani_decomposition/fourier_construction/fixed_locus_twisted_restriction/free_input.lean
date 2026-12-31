module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.BooleanAlgebra

public section
namespace HodgeAtoms

/-- At every unoccupied slot the summed power and insertion recover the
unique incoming marking. The last coordinate carries the output. -/
theorem bigJFixed_free_input {m n s : ℕ} {A Γ : Type*} [AddCommMonoid A] [Zero Γ]
    (σ : Fin m → Fin s) (d : Fin s → Γ) (u : Fin n ↪ Fin s)
    (k : Fin m → ℕ) (src : Fin m → A) (out : A) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    (∀ i, i ∉ Set.range u ↔ (slots i).card = 1 ∧ d i = 0) →
    let free := (Finset.univ.map u)ᶜ
    let k₀ := fun i => ∑ a ∈ slots i, k a
    let src₀ := Fin.snoc (α := fun _ => A) (fun i => ∑ a ∈ slots i, src a) out
    (∀ a, σ a ∈ free → k₀ (σ a) = k a) ∧
    (∀ a, σ a ∈ free → src₀ (σ a).castSucc = src a) ∧
    src₀ (Fin.last s) = out := by
  intro slots h free k₀ src₀
  have single (a) (ha : σ a ∈ free) : slots (σ a) = {a} := by
    have hn : σ a ∉ Set.range u := by
      rintro ⟨j,hj⟩
      exact Finset.mem_compl.mp ha (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp ((h _).mp hn).1
    have mem : a ∈ slots (σ a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    rw [hb, Finset.mem_singleton] at mem
    exact hb.trans (congrArg _ mem.symm)
  refine ⟨fun a ha => ?_,fun a ha => ?_,Fin.snoc_last _ _⟩
  · simp only [k₀, single a ha, Finset.sum_singleton]
  · simp only [src₀, Fin.snoc_castSucc, single a ha, Finset.sum_singleton]

end HodgeAtoms
