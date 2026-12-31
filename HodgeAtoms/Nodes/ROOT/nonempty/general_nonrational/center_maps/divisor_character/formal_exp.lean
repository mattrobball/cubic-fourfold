module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp

public section

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

@[blueprint "ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp"]
theorem HodgeAtoms.center_maps_formal_exp
    {M K : Type*} [AddCommMonoid M] [Field K] [CharZero K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (n : ℕ) :
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries (Fin n) B
    ∃ Exp : S → S,
      (∀ f : S,
        ((MvPowerSeries.coeff (0 : Fin n →₀ ℕ) f).coeff (0 : M)) = 0 →
        ∀ β : M, ∀ I : Fin n →₀ ℕ,
          ∃ N : ℕ,
            (∀ k : ℕ, N ≤ k →
              ((MvPowerSeries.coeff I (f ^ k)).coeff β) = 0) ∧
            ((MvPowerSeries.coeff I (Exp f)).coeff β) =
              ∑ k ∈ Finset.range N,
                ((MvPowerSeries.coeff I (f ^ k)).coeff β) *
                  ((Nat.factorial k : K)⁻¹)) ∧
      Exp 0 = 1 ∧
      ∀ f g : S,
        ((MvPowerSeries.coeff (0 : Fin n →₀ ℕ) f).coeff (0 : M)) = 0 →
        ((MvPowerSeries.coeff (0 : Fin n →₀ ℕ) g).coeff (0 : M)) = 0 →
        Exp (f + g) = Exp f * Exp g := by
  exact ⟨NormedSpace.exp,
    HodgeAtoms.novikovFormalExp_spec (σ := Fin n) energy positive⟩
