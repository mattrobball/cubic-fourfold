module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import Mathlib.Tactic

public section

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The ramification index of `r` as a natural number is `r - 1` for even `r` and
`2 * (r - 1)` for odd `r`. -/
theorem ramificationIndex_eq_ite (r : ℕ) (hr : 2 ≤ r) :
    (if Even r then r - 1 else 2 * (r - 1) : ℕ)
      = ramificationIndex (r : ℤ) (by exact_mod_cast hr) := by
  have key := ramificationIndex_natCast (r := (r : ℤ)) (hr := by exact_mod_cast hr)
  have h1 : (1 : ℕ) ≤ r := by omega
  by_cases hE : Even r
  · have hE' : Even (r : ℤ) := by
      obtain ⟨k, hk⟩ := hE
      exact ⟨(k : ℤ), by rw [hk]; push_cast; ring⟩
    rw [if_pos hE]
    rw [if_pos hE'] at key
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub h1
    rw [← hcast] at key
    exact (Int.ofNat_inj.mp key).symm
  · have hE' : ¬ Even (r : ℤ) := by
      rintro ⟨k, hk⟩
      have h2r : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hk0 : 0 ≤ k := by omega
      exact hE ⟨k.toNat, by omega⟩
    rw [if_neg hE]
    rw [if_neg hE'] at key
    have hcast : ((2 * (r - 1) : ℕ) : ℤ) = 2 * ((r : ℤ) - 1) := by
      push_cast [Nat.cast_sub h1]; ring
    rw [← hcast] at key
    exact (Int.ofNat_inj.mp key).symm

/-- If a natural number `n` is even, then `2 - n` (in `ℤ`) is even. -/
theorem even_two_sub_of_even {n : ℕ} (h : Even n) : Even (2 - (n : ℤ)) := by
  obtain ⟨q, hq⟩ := even_iff_two_dvd.mp h
  have h2 : (n : ℤ) = 2 * (q : ℤ) := by
    rw [hq]
    norm_cast
  exact ⟨1 - (q : ℤ), by rw [h2]; ring⟩

end HodgeAtoms
