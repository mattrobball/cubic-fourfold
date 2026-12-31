module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import all HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- Reindexing along a translated inclusion `l ↦ (l + a, 0)` always exists:
the reindexed family at `(x, 0)` is the original family at `x - a`, and it
vanishes at second coordinate nonzero. -/
theorem fourierCoefficientReindex_exists_shift {L M A : Type*} [AddCommGroup L]
    [AddCommMonoid A] (a : L) (v : L → M → A) :
    ∃ out : (L × ℤ) → M → A,
      FourierCoefficientReindex (fun l : L => ((l + a, (0 : ℤ)) : L × ℤ)) v out ∧
      ∀ x m, out x m = if x.2 = 0 then v (x.1 - a) m else 0 := by
  refine ⟨fun x m => if x.2 = 0 then v (x.1 - a) m else 0, ?_, fun x m => rfl⟩
  intro x m
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset (Set.finite_singleton (x.1 - a)) ?_
    intro d hd
    rw [Set.mem_singleton_iff]
    have h1 : d + a = x.1 := congrArg Prod.fst hd.1
    rw [← h1]
    exact (add_sub_cancel_right d a).symm
  · by_cases hx : x.2 = 0
    · have hx_eq : x = (x.1, 0) := Prod.ext rfl hx
      have hmem : (x.1 - a) ∈ {β : L | ((β + a, (0 : ℤ)) : L × ℤ) = x} := by
        show ((x.1 - a) + a, (0 : ℤ)) = x
        rw [hx_eq]
        exact Prod.ext (sub_add_cancel x.1 a) rfl
      dsimp only
      rw [if_pos hx, SourceMapInjective.fibreSum, finsum_mem_def,
        finsum_eq_single _ (x.1 - a) (by
          intro β hβ
          apply Set.indicator_of_notMem
          intro hmemβ
          apply hβ
          have h1 : β + a = x.1 := congrArg Prod.fst hmemβ
          rw [← h1]
          exact (add_sub_cancel_right β a).symm),
        Set.indicator_of_mem hmem]
    · dsimp only
      rw [if_neg hx, SourceMapInjective.fibreSum, finsum_mem_def]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro β
      by_cases hβ : β ∈ {β : L | ((β + a, (0 : ℤ)) : L × ℤ) = x}
      · exfalso
        apply hx
        have h2 : (0 : ℤ) = x.2 := congrArg Prod.snd hβ
        exact h2.symm
      · exact Set.indicator_of_notMem hβ _

end HodgeAtoms
