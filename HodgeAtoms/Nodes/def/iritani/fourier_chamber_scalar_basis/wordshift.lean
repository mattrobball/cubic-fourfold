module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.wordweight
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Iterating the one-step word shift: `word (i+m) (j+m)` of a scalar tuple
equals `word i j` of the tuple translated by `-m • (s+q)`, at the cost of
raising the weight by `m` times the weight of `s+q`. -/
theorem fourierChamberWords_word_add_add {K : ℕ} {L J V : Type} [AddCommGroup L]
    [LinearOrder J] [AddCommGroup V] [Module ℂ V]
    {Q : AddSubmonoid L} {s q : L} (hy : s + q ∈ Q)
    {weight : L →+ ℤ} {theta : J → ℤ} {deg : Fin K → ℕ}
    {word : ℕ → ℕ → (Fin K → L → (J →₀ ℕ) → Polynomial ℂ) → V}
    (hshift : ∀ (w : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      word (i + 1) (j + 1) c = word i j (fun t l m => c t (l - (s + q)) m))
    (m i j : ℕ) (w : ℤ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ)
    (hc : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) :
    word (i + m) (j + m) c =
      word i j (fun t l mm => c t (l - m • (s + q)) mm) := by
  induction m generalizing w c with
  | zero => simp
  | succ m ih =>
    have hweight1 : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta
        (w + weight (s + q) - deg t)
        ((fun t l mm => c t (l - (s + q)) mm) t) := by
      intro t
      rw [show w + weight (s + q) - (deg t : ℤ) =
        (w - (deg t : ℤ)) + weight (s + q) by ring]
      exact fourierChamberScalarWeight_translateSub (hc t) hy
    have ih2 := ih (w + weight (s + q)) (fun t l mm => c t (l - (s + q)) mm) hweight1
    have hfam : (fun t l mm => c t ((l - m • (s + q)) - (s + q)) mm) =
        (fun t l mm => c t (l - ((m + 1) • (s + q))) mm) := by
      funext t l mm
      have heq : (l - m • (s + q)) - (s + q) = l - ((m + 1) • (s + q)) := by
        rw [add_nsmul, one_nsmul]; abel
      rw [heq]
    calc word (i + (m + 1)) (j + (m + 1)) c
        = word ((i + m) + 1) ((j + m) + 1) c := by
          rw [show i + (m + 1) = (i + m) + 1 by omega,
            show j + (m + 1) = (j + m) + 1 by omega]
      _ = word (i + m) (j + m) (fun t l mm => c t (l - (s + q)) mm) :=
          hshift w (i + m) (j + m) c hc
      _ = word i j (fun t l mm => c t ((l - m • (s + q)) - (s + q)) mm) := ih2
      _ = word i j (fun t l mm => c t (l - ((m + 1) • (s + q))) mm) := by
          rw [hfam]

/-- Reducing a word by the common minimum of its two shifts: `word i j`
equals the word with only the excess shifts, of the tuple translated by
`-min(i,j) • (s+q)`. -/
theorem fourierChamberWords_word_reduce {K : ℕ} {L J V : Type} [AddCommGroup L]
    [LinearOrder J] [AddCommGroup V] [Module ℂ V]
    {Q : AddSubmonoid L} {s q : L} (hy : s + q ∈ Q)
    {weight : L →+ ℤ} {theta : J → ℤ} {deg : Fin K → ℕ}
    {word : ℕ → ℕ → (Fin K → L → (J →₀ ℕ) → Polynomial ℂ) → V}
    (hshift : ∀ (w : ℤ) (i j : ℕ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ),
      (∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) →
      word (i + 1) (j + 1) c = word i j (fun t l m => c t (l - (s + q)) m))
    (i j : ℕ) (w : ℤ) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ)
    (hc : ∀ t, FourierChamberScalarWeight (Q : Set L) weight theta (w - deg t) (c t)) :
    word i j c =
      word (i - min i j) (j - min i j)
        (fun t l mm => c t (l - (min i j) • (s + q)) mm) := by
  have h := fourierChamberWords_word_add_add hy hshift (min i j)
    (i - min i j) (j - min i j) w c hc
  rw [Nat.sub_add_cancel (min_le_left i j), Nat.sub_add_cancel (min_le_right i j)] at h
  exact h

end HodgeAtoms
