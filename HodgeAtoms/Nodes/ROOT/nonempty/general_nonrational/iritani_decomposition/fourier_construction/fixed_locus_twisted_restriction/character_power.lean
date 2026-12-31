module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.generic_cocharacter_coefficient_vanishing

public section
open HodgeAtoms.Stack

namespace HodgeAtoms
universe u

/-- In rank one the entire common Chow denominator can be cleared by
one coordinate character power, up to a nonzero rational scalar. -/
theorem bigJFixed_character_power (s : equivariantChowDenominators.{u} 1) :
    ∃ (m : ℕ) (q : ℚ), q ≠ 0 ∧ s.val =
      q • (equivariantChowCharacterGenerator (r := 1)
        (Finsupp.single (ULift.up (0 : Fin 1)) 1)) ^ m := by
  let j : ULift.{u} (Fin 1) := ⟨0⟩
  have gen (a : ℤ) : equivariantChowCharacterGenerator (r := 1) (Finsupp.single j a) =
      (a : ℚ) • SymmetricAlgebra.ι ℚ _ (characterLatticeBasis 1 j) := by
    refine (characterGenerator_eq_sum (Finsupp.single j a)).trans ?_
    rw [Finsupp.sum_single_index (by simp)]
  obtain ⟨s, hs⟩ := s
  dsimp only
  rw [equivariantChowDenominators_eq] at hs
  induction hs using Submonoid.closure_induction with
  | one => exact ⟨0, 1, one_ne_zero, by rw [pow_zero, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, a, ha, rfl⟩ := hx
    obtain ⟨n, b, hb, rfl⟩ := hy
    exact ⟨m+n, a*b, mul_ne_zero ha hb, by rw [pow_add, smul_mul_smul_comm]⟩
  | mem x hx =>
    obtain ⟨χ, hχ, rfl⟩ := hx
    let f : ULift.{u} (Fin 1) →₀ ℤ := χ
    have hf : f = Finsupp.single j (f j) := by
      apply Finsupp.ext
      intro i
      rw [Subsingleton.elim i j, Finsupp.single_eq_same]
    have hn : f j ≠ 0 := fun h => hχ (show f = 0 from hf.trans (by rw [h, Finsupp.single_zero]))
    refine ⟨1, (f j : ℚ), by exact_mod_cast hn, ?_⟩
    change equivariantChowCharacterGenerator (r := 1) f =
      (f j : ℚ) • equivariantChowCharacterGenerator (r := 1) (Finsupp.single j 1) ^ 1
    conv_lhs => rw [hf]
    rw [gen, gen, Int.cast_one, one_smul, pow_one]

end HodgeAtoms
