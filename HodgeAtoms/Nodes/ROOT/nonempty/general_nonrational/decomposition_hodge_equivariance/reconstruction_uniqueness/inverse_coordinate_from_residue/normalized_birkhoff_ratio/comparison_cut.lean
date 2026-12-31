module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section
open scoped Classical
namespace HodgeAtoms

/-- A common cut for a finite set of energies and all ambient monomials used by the slice. -/
theorem finiteSlice_approximation_cut {K J D : Type} [Fintype K] [LinearOrder J]
    (coordinates : K → J →₀ ℂ) (height : J → ℕ)
    (energy : ℝ) (Kpair : Finset D) (cost : D → ℝ) (m0 : K →₀ ℕ) :
    ∃ cut : ℕ, energy < (cut : ℝ) ∧ (∀ dk ∈ Kpair, cost dk < (cut : ℝ)) ∧
      ∀ (m' : K →₀ ℕ) (mJ : J →₀ ℕ), Finsupp.degree m' ≤ Finsupp.degree m0 →
      mJ ∈ ((Finset.univ.biUnion fun α => (coordinates α).support).finsupp
        fun _ => Finset.range (Finsupp.degree m' + 1)).filter
          (fun mJ => Finsupp.degree mJ = Finsupp.degree m') →
      mJ.sum (fun _ a => a) < cut ∧ ∀ a ∈ mJ.support, height a < cut := by
  let low (cut : ℕ) (mJ : J →₀ ℕ) := mJ.sum (fun _ a => a) < cut ∧ ∀ a ∈ mJ.support, height a < cut
  let supportJ : Finset J := Finset.univ.biUnion fun α => (coordinates α).support
  let cutE : ℕ := Nat.ceil (max 0 (energy)) + 1
  let cutCt : ℕ := Kpair.sup (fun dk => Nat.ceil (max 0 (cost dk)) + 1)
  let cutSupp : ℕ := supportJ.sup (fun a => height a + 1)
  let cut : ℕ := max (max cutE cutCt) (max (Finsupp.degree m0 + 1) cutSupp)
  have hcut_eW : energy < (cut : ℝ) := by
    have h1 : energy < (cutE : ℝ) := by
      have hle := Nat.le_ceil (max 0 (energy))
      have h2 : energy ≤ max 0 (energy) := le_max_right _ _
      dsimp only [cutE]; rw [Nat.cast_add, Nat.cast_one]; exact lt_add_of_le_of_pos (h2.trans hle) zero_lt_one
    have h2 : cutE ≤ cut := (le_max_left _ _).trans (le_max_left _ _)
    exact lt_of_lt_of_le h1 (Nat.cast_le.mpr h2)
  have hcut_Ct : ∀ dk ∈ Kpair, cost dk < (cut : ℝ) := by
    intro dk hdk
    have h1 : cost dk < (Nat.ceil (max 0 (cost dk)) + 1 : ℝ) := by
      have hle := Nat.le_ceil (max 0 (cost dk))
      have h2 : cost dk ≤ max 0 (cost dk) := le_max_right _ _
      exact lt_add_of_le_of_pos (h2.trans hle) zero_lt_one
    have h2 : Nat.ceil (max 0 (cost dk)) + 1 ≤ cutCt :=
      Finset.le_sup (f := fun dk : D => Nat.ceil (max 0 (cost dk)) + 1) hdk
    have h3 : cutCt ≤ cut := (le_max_right _ _).trans (le_max_left _ _)
    exact lt_of_lt_of_le h1 (by simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (h2.trans h3))
  have hcut_low : ∀ (m' : K →₀ ℕ) (mJ : J →₀ ℕ),
      Finsupp.degree m' ≤ Finsupp.degree m0 →
      mJ ∈ (supportJ.finsupp fun _ => Finset.range (Finsupp.degree m' + 1)).filter
        (fun mJ => Finsupp.degree mJ = Finsupp.degree m') →
      low cut mJ := by
    intro m' mJ hm' hmJ
    rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hmJ
    refine ⟨?_, ?_⟩
    · change Finsupp.degree mJ < cut
      rw [hmJ.2]
      have h1 : Finsupp.degree m0 + 1 ≤ cut := (le_max_left _ _).trans (le_max_right _ _)
      exact Nat.lt_of_succ_le ((Nat.succ_le_succ hm').trans h1)
    · intro a ha
      have haS : a ∈ supportJ := hmJ.1.1 ha
      have h1 : height a + 1 ≤ cutSupp := Finset.le_sup (f := fun b : J => height b + 1) haS
      have h2 : cutSupp ≤ cut := (le_max_right _ _).trans (le_max_right _ _)
      exact Nat.lt_of_succ_le (h1.trans h2)
  exact ⟨cut, hcut_eW, hcut_Ct, hcut_low⟩

end HodgeAtoms
