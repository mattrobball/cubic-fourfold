module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Basic

public section

namespace HodgeAtoms

open scoped Classical in
/-- The word of a scalar family: the `W`-word of the dressed series chosen from an input of the
positive series of the scalars, or zero if there is none. All types and maps are arbitrary. -/
noncomputable def fourierFrameWord {scalars pos rat V : Type} [Zero V]
    (inp : ℤ → pos → rat → Prop) (posF : scalars → pos) (W : ℕ → ℕ → rat → V)
    (i j : ℕ) (c : scalars) : V :=
  if h : ∃ w R, inp w (posF c) R then W i j h.choose_spec.choose else 0

/-- The word of the scalars is the `W`-word of every dressed series of their positive series,
when the dressed series is determined by the positive series. -/
theorem fourierFrameWord_eq {scalars pos rat V : Type} [Zero V]
    (inp : ℤ → pos → rat → Prop) (posF : scalars → pos) (W : ℕ → ℕ → rat → V)
    (hdet : ∀ (w w' : ℤ) (p : pos) (R R' : rat), inp w p R → inp w' p R' → R = R')
    (w : ℤ) (c : scalars) (R : rat) (hR : inp w (posF c) R) (i j : ℕ) :
    fourierFrameWord inp posF W i j c = W i j R := by
  have hex : ∃ w R, inp w (posF c) R := ⟨w, R, hR⟩
  unfold fourierFrameWord
  rw [dif_pos hex]
  congr 1
  exact hdet _ _ _ _ _ hex.choose_spec.choose_spec hR

/-- Words are additive on scalars of the same weight, when positive series and their words are
additive and sums of inputs are inputs. -/
theorem fourierFrameWord_add {scalars pos rat V : Type} [Zero V] [AddCommMonoid V]
    [AddCommMonoid scalars] [AddCommMonoid pos] [AddCommMonoid rat]
    (inp : ℤ → pos → rat → Prop) (posF : scalars → pos) (W : ℕ → ℕ → rat → V)
    (hdet : ∀ (w w' : ℤ) (p : pos) (R R' : rat), inp w p R → inp w' p R' → R = R')
    (hadd : ∀ (w : ℤ) (p p' : pos) (R R' : rat), inp w p R → inp w p' R' →
      inp w (p + p') (R + R'))
    (hposadd : ∀ c c' : scalars, posF (c + c') = posF c + posF c')
    (hWadd : ∀ (i j : ℕ) (R R' : rat), W i j (R + R') = W i j R + W i j R')
    (w : ℤ) (i j : ℕ) (c c' : scalars)
    (hc : ∃ R, inp w (posF c) R) (hc' : ∃ R, inp w (posF c') R) :
    fourierFrameWord inp posF W i j (c + c') =
      fourierFrameWord inp posF W i j c + fourierFrameWord inp posF W i j c' := by
  obtain ⟨R, hR⟩ := hc
  obtain ⟨R', hR'⟩ := hc'
  have hsum : inp w (posF (c + c')) (R + R') := by
    rw [hposadd]
    exact hadd w _ _ _ _ hR hR'
  rw [fourierFrameWord_eq inp posF W hdet w (c + c') (R + R') hsum i j,
    fourierFrameWord_eq inp posF W hdet w c R hR i j,
    fourierFrameWord_eq inp posF W hdet w c' R' hR' i j, hWadd]

/-- The shift rule for words: shifting both indices answers to shifting the scalars, when the
shifted scalars have a dressed series whose words are the shifted words. -/
theorem fourierFrameWord_shift {scalars pos rat V : Type} [Zero V]
    (inp : ℤ → pos → rat → Prop) (posF : scalars → pos) (W : ℕ → ℕ → rat → V)
    (shiftc : scalars → scalars)
    (hdet : ∀ (w w' : ℤ) (p : pos) (R R' : rat), inp w p R → inp w' p R' → R = R')
    (w w' : ℤ) (c : scalars) (R R' : rat)
    (hR : inp w (posF c) R) (hR' : inp w' (posF (shiftc c)) R')
    (hW : ∀ i j : ℕ, W (i + 1) (j + 1) R = W i j R') (i j : ℕ) :
    fourierFrameWord inp posF W (i + 1) (j + 1) c =
      fourierFrameWord inp posF W i j (shiftc c) := by
  rw [fourierFrameWord_eq inp posF W hdet w c R hR (i + 1) (j + 1),
    fourierFrameWord_eq inp posF W hdet w' (shiftc c) R' hR' i j, hW]

end HodgeAtoms
