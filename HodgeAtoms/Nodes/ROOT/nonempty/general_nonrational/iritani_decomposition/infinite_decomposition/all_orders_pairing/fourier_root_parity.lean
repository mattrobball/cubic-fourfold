module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

public noncomputable section

open scoped Classical BigOperators
open HodgeAtoms

namespace HodgeAtoms

/-- A chamber scalar action can be transported across an equality of integer indices in the
index family of the input projection. -/
theorem fourierChamberScalarAction_cast_index
    {L J H : Type} [AddCommMonoid L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {X : ℤ → Type*} (theta : J → ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ)
    (out : L → (J →₀ ℕ) → Polynomial H)
    (proj : ∀ w, X w → (L → (J →₀ ℕ) → Polynomial H))
    {a b : ℤ} (h : a = b) (x : X a)
    (hact : FourierChamberScalarAction theta c (proj a x) out) :
    FourierChamberScalarAction theta c (proj b (h ▸ x)) out := by
  cases h
  exact hact

/-- A scalar action of the chamber scalar algebra preserves vanishing of odd root exponents
when both the scalar and the input vanish at odd root exponents. -/
theorem fourierChamberScalarAction_zero_of_odd_root
    {A J H : Type} [AddCommGroup A] [LinearOrder J] [Ring H] [Algebra ℂ H]
    (theta : J → ℤ) (c : (A × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
    (v out : (A × ℤ) → (J →₀ ℕ) → Polynomial H)
    (hc : ∀ x m, Odd x.2 → c x m = 0)
    (hv : ∀ x m, Odd x.2 → v x m = 0)
    (hact : FourierChamberScalarAction theta c v out) :
    ∀ x m, Odd x.2 → out x m = 0 := by
  intro x m hx
  rw [(fourierChamberScalarAction_spec theta c v out hact x m).2]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨⟨lc, mc⟩, ⟨lv, mv⟩⟩
  dsimp only
  by_cases hcond : lc + lv = x ∧ mc + mv = m ∧ (∀ j, Odd (theta j) → m j ≤ 1)
  · rw [if_pos hcond]
    have hroot : lc.2 + lv.2 = x.2 := congrArg Prod.snd hcond.1
    have hsumodd : Odd (lc.2 + lv.2) := by rw [hroot]; exact hx
    rcases Int.even_or_odd lc.2 with hlc | hlc
    · have hlv : Odd lv.2 := by
        rcases hlc with ⟨a, ha⟩
        rcases hsumodd with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      rw [hv lv mv hlv]
      simp
    · rw [hc lc mc hlc]
      simp
  · rw [if_neg hcond]

/-- A scalar action of the chamber scalar algebra preserves vanishing of even root exponents
when the scalar vanishes at odd root exponents and the input vanishes at even root exponents. -/
theorem fourierChamberScalarAction_zero_of_even_root
    {A J H : Type} [AddCommGroup A] [LinearOrder J] [Ring H] [Algebra ℂ H]
    (theta : J → ℤ) (c : (A × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
    (v out : (A × ℤ) → (J →₀ ℕ) → Polynomial H)
    (hc : ∀ x m, Odd x.2 → c x m = 0)
    (hv : ∀ x m, Even x.2 → v x m = 0)
    (hact : FourierChamberScalarAction theta c v out) :
    ∀ x m, Even x.2 → out x m = 0 := by
  intro x m hx
  rw [(fourierChamberScalarAction_spec theta c v out hact x m).2]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨⟨lc, mc⟩, ⟨lv, mv⟩⟩
  dsimp only
  by_cases hcond : lc + lv = x ∧ mc + mv = m ∧ (∀ j, Odd (theta j) → m j ≤ 1)
  · rw [if_pos hcond]
    have hroot : lc.2 + lv.2 = x.2 := congrArg Prod.snd hcond.1
    have hsumEven : Even (lc.2 + lv.2) := by rw [hroot]; exact hx
    rcases Int.even_or_odd lc.2 with hlc | hlc
    · have hlv : Even lv.2 := by
        rcases hlc with ⟨a, ha⟩
        rcases hsumEven with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      rw [hv lv mv hlv]
      simp
    · rw [hc lc mc hlc]
      simp
  · rw [if_neg hcond]

/-- A coefficient reindexing whose exponent has even root second coordinate vanishes at
odd root exponents. -/
theorem fourierCoefficientReindex_zero_of_even_root
    {D A M N : Type} [AddCommMonoid N]
    (e : D → A × ℤ) (v : D → M → N) (out : A × ℤ → M → N)
    (he : ∀ d, Even (e d).2)
    (h : FourierCoefficientReindex e v out) :
    ∀ x m, Odd x.2 → out x m = 0 := by
  intro x m hx
  apply fourierCoefficientReindex_eq_zero h x m
  intro d hd
  have hroot : x.2 = (e d).2 := by rw [hd]
  exfalso
  rcases hx with ⟨a, ha⟩
  rcases he d with ⟨b, hb⟩
  omega

/-- A coefficient reindexing whose exponent has odd root second coordinate vanishes at
even root exponents. -/
theorem fourierCoefficientReindex_zero_of_odd_root
    {D A M N : Type} [AddCommMonoid N]
    (e : D → A × ℤ) (v : D → M → N) (out : A × ℤ → M → N)
    (he : ∀ d, Odd (e d).2)
    (h : FourierCoefficientReindex e v out) :
    ∀ x m, Even x.2 → out x m = 0 := by
  intro x m hx
  apply fourierCoefficientReindex_eq_zero h x m
  intro d hd
  have hroot : x.2 = (e d).2 := by rw [hd]
  exfalso
  rcases hx with ⟨a, ha⟩
  rcases he d with ⟨b, hb⟩
  omega

end HodgeAtoms
