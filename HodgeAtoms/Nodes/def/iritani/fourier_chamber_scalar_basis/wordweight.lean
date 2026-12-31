module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- The sum of two scalar families of the same weight, over the same allowed
set, again has that weight. -/
theorem fourierChamberScalarWeight_add {L J : Type} {R : Type*} [Semiring R]
    {allowed : Set L} {degree : L → ℤ} {bulk : J → ℤ} {w : ℤ}
    {c c' : L → (J →₀ ℕ) → Polynomial R}
    (hc : FourierChamberScalarWeight allowed degree bulk w c)
    (hc' : FourierChamberScalarWeight allowed degree bulk w c') :
    FourierChamberScalarWeight allowed degree bulk w (c + c') := by
  obtain ⟨hc1, hc2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp hc
  obtain ⟨hc1', hc2'⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp hc'
  refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
  · intro l m hl
    simp only [Pi.add_apply, hc1 l m hl, hc1' l m hl, add_zero]
  · intro l m kk hne
    have hcoeff : ((c + c') l m).coeff kk =
        (c l m).coeff kk + (c' l m).coeff kk := by
      simp [Pi.add_apply]
    rw [hcoeff] at hne
    by_cases h0 : (c l m).coeff kk = 0
    · have hne' : (c' l m).coeff kk ≠ 0 := by
        intro hz
        apply hne
        rw [h0, hz, add_zero]
      exact hc2' l m kk hne'
    · exact hc2 l m kk h0

/-- A finite sum of scalar families of the same weight, over the same allowed
set, again has that weight. -/
theorem fourierChamberScalarWeight_wordSum {L J : Type} {R α : Type*} [Semiring R] [AddCommGroup L]
    {allowed : Set L} {degree : L → ℤ} {bulk : J → ℤ} {w : ℤ}
    {s : Finset α} {f : α → L → (J →₀ ℕ) → Polynomial R}
    (hf : ∀ a ∈ s, FourierChamberScalarWeight allowed degree bulk w (f a)) :
    FourierChamberScalarWeight allowed degree bulk w (∑ a ∈ s, f a) := by
  refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
  · intro l m hl
    have hev : (∑ a ∈ s, f a) l m = ∑ a ∈ s, f a l m := by
      simp [Finset.sum_apply]
    rw [hev]
    apply Finset.sum_eq_zero
    intro a ha
    exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hf a ha)).1 l m hl
  · intro l m kk hne
    have hcoeff : ((∑ a ∈ s, f a) l m).coeff kk =
        ∑ a ∈ s, (f a l m).coeff kk := by
      simp [Finset.sum_apply]
    rw [hcoeff] at hne
    have hex : ∃ a ∈ s, (f a l m).coeff kk ≠ 0 := by
      by_contra! hcon
      exact hne (Finset.sum_eq_zero hcon)
    obtain ⟨a, ha, hane⟩ := hex
    exact ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hf a ha)).2 l m kk hane

/-- Translating a scalar family by subtracting an allowed exponent `a`
raises its weight by the weight of `a`, and keeps it supported on the
allowed set when `a` does. -/
theorem fourierChamberScalarWeight_translateSub {L J : Type} {R : Type*} [Semiring R]
    [AddCommGroup L] {degree : L →+ ℤ} {bulk : J → ℤ} {w : ℤ}
    {Q : AddSubmonoid L} {c : L → (J →₀ ℕ) → Polynomial R} {a : L}
    (hc : FourierChamberScalarWeight (Q : Set L) (fun l => degree l) bulk w c)
    (ha : a ∈ Q) :
    FourierChamberScalarWeight (Q : Set L) (fun l => degree l) bulk (w + degree a)
      (fun l m => c (l - a) m) := by
  obtain ⟨hc1, hc2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp hc
  refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
  · intro l m hl
    apply hc1
    rcases hl with hl | hodd
    · left
      intro hmem
      apply hl
      have hmemQ : l - a ∈ Q := SetLike.mem_coe.mp hmem
      have heq : l = (l - a) + a := by abel
      rw [heq]
      exact SetLike.mem_coe.mpr (add_mem hmemQ ha)
    · exact Or.inr hodd
  · intro l m kk hne
    have h2 := hc2 (l - a) m kk hne
    simp only [map_sub] at h2
    linarith

/-- Translating a scalar family by adding an exponent `a` lowers its weight
by the weight of `a`, provided the translated family is still supported on
the allowed set. -/
theorem fourierChamberScalarWeight_translateAdd {L J : Type} {R : Type*} [Semiring R]
    [AddCommGroup L] {degree : L →+ ℤ} {bulk : J → ℤ} {w : ℤ}
    {Q : AddSubmonoid L} {c : L → (J →₀ ℕ) → Polynomial R} {a : L}
    (hc : FourierChamberScalarWeight (Q : Set L) (fun l => degree l) bulk w c)
    (hsupp : ∀ l m, c (l + a) m ≠ 0 → l ∈ (Q : Set L)) :
    FourierChamberScalarWeight (Q : Set L) (fun l => degree l) bulk (w - degree a)
      (fun l m => c (l + a) m) := by
  obtain ⟨hc1, hc2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp hc
  refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
  · intro l m hl
    show c (l + a) m = 0
    by_cases hne : c (l + a) m = 0
    · exact hne
    · exfalso
      rcases hl with hl | hodd
      · exact hl (hsupp l m hne)
      · exact hne (hc1 (l + a) m (Or.inr hodd))
  · intro l m kk hne
    have h2 := hc2 (l + a) m kk hne
    simp only [map_add] at h2
    linarith

end HodgeAtoms
