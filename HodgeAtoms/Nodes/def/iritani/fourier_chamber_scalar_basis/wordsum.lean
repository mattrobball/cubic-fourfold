module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordweight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- A word of the zero scalar tuple is zero, from additivity applied twice
to the zero tuple. -/
theorem fourierChamberWords_word_zero {K : ℕ} {L J V : Type} [AddCommGroup L]
    [LinearOrder J] [AddCommGroup V] [Module ℂ V]
    {Q : AddSubmonoid L} {weight : L →+ ℤ} {theta : J → ℤ} {deg : Fin K → ℕ}
    {word : ℕ → ℕ → (Fin K → L → (J →₀ ℕ) → Polynomial ℂ) → V}
    (hadd : ∀ (w : ℤ) (i j : ℕ) (c c' : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c' t)) →
      word i j (c + c') = word i j c + word i j c')
    (w : ℤ) (i j : ℕ) :
    word i j 0 = 0 := by
  have h0 : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t)
      ((0 : Fin K → L → (J →₀ ℕ) → Polynomial ℂ) t) := by
    intro t
    refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
    · intro l m _
      simp
    · intro l m kk hne
      simp at hne
  have hz := hadd w i j 0 0 h0 h0
  simp only [add_zero] at hz
  calc word i j 0 = (word i j 0 + word i j 0) - word i j 0 := by abel
    _ = word i j 0 - word i j 0 := by rw [← hz]
    _ = 0 := sub_self _

/-- A word of a finite sum of scalar tuples of the same weight is the finite
sum of the words, from additivity of words. -/
theorem fourierChamberWords_word_sum {K : ℕ} {L J V : Type} {α : Type*} [AddCommGroup L]
    [LinearOrder J] [AddCommGroup V] [Module ℂ V]
    {Q : AddSubmonoid L} {weight : L →+ ℤ} {theta : J → ℤ} {deg : Fin K → ℕ}
    {word : ℕ → ℕ → (Fin K → L → (J →₀ ℕ) → Polynomial ℂ) → V}
    (hadd : ∀ (w : ℤ) (i j : ℕ) (c c' : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c' t)) →
      word i j (c + c') = word i j c + word i j c')
    {s : Finset α} {f : α → Fin K → L → (J →₀ ℕ) → Polynomial ℂ}
    (w : ℤ) (i j : ℕ)
    (hf : ∀ a ∈ s, ∀ t,
      FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (f a t)) :
    word i j (∑ a ∈ s, f a) = ∑ a ∈ s, word i j (f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, fourierChamberWords_word_zero hadd w i j]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ x ∈ s, ∀ t,
        FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (f x t) :=
      fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum_w : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t)
        ((∑ x ∈ s, f x) t) := by
      intro t
      rw [Finset.sum_apply]
      exact fourierChamberScalarWeight_wordSum (fun x hx => hf_s x hx t)
    rw [hadd w i j (f a) (∑ x ∈ s, f x) hf_a hsum_w, ih hf_s]

end HodgeAtoms
