module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A formally smooth morphism of schemes lifts along any closed immersion with nilpotent
ideal sheaf and affine target: factor the immersion into first-order thickenings given by
successive powers of the ideal, and lift step by step. -/
@[blueprint "formally_smooth_lift_of_nilpotent"]
theorem formally_smooth_lift_of_nilpotent {S T T' Y : Scheme.{u}} (q : Y ⟶ S)
    [TauCeti.AlgebraicGeometry.FormallySmooth q] (i : T ⟶ T') [IsClosedImmersion i]
    (hni : IsNilpotent (Scheme.Hom.ker i)) [IsAffine T'] (g : T ⟶ Y) (h : T' ⟶ S)
    (w : g ≫ q = i ≫ h) : ∃ l : T' ⟶ Y, i ≫ l = g ∧ l ≫ q = h := by
  obtain ⟨n, hn⟩ := hni
  suffices lift : ∀ (n : ℕ) {A B : Scheme.{u}} (j : A ⟶ B)
      [IsClosedImmersion j] [IsAffine B], j.ker ^ n = ⊥ →
      ∀ (a : A ⟶ Y) (b : B ⟶ S), a ≫ q = j ≫ b →
        ∃ l : B ⟶ Y, j ≫ l = a ∧ l ≫ q = b from
    lift n i hn g h w
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B j _ _ hn a b w
    by_cases hs : n ≤ 2
    · letI : IsFirstOrderThickening j := ⟨by
        rw [← pow_two, ← le_bot_iff, ← hn]
        exact j.ker.pow_le_pow_right hs⟩
      exact TauCeti.AlgebraicGeometry.FormallySmooth.exists_lift j a b w
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      let k := (j.ker ^ (m + 1)).subschemeι
      let j' := IsClosedImmersion.lift k j (j.ker.ker_subschemeι_pow_le (by omega))
      obtain ⟨hk, hj, hpow⟩ := IsThickening.factor_firstOrder j hn
      letI : IsFirstOrderThickening k := hk
      letI : IsThickening j' := hj
      letI : IsAffine ((j.ker ^ (m + 1)).subscheme) :=
        isAffine_of_isAffineHom k
      have hjk : j' ≫ k = j := IsClosedImmersion.lift_fac _ _ _
      have w' : a ≫ q = j' ≫ k ≫ b := by rw [← Category.assoc, hjk, w]
      obtain ⟨l', hj'l', hl'q⟩ := ih (m + 1) (by omega) j' hpow a (k ≫ b) w'
      obtain ⟨l, hkl, hlq⟩ := TauCeti.AlgebraicGeometry.FormallySmooth.exists_lift k l' b hl'q
      exact ⟨l, by rw [← hjk, Category.assoc, hkl, hj'l'], hlq⟩

end HodgeAtoms
