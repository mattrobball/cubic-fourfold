module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The degree-zero case of the triple-root criterion
-/

@[expose] public section

open Polynomial

/-- A monic polynomial of degree zero divides the zeroth powers of a monic polynomial
and its first two formal derivatives. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_criterion.degree_zero"]
theorem HodgeAtoms.triple_root_criterion_degree_zero {R : Type*} [CommRing R]
    (f g : R[X]) (_hf : f.Monic) (hg : g.Monic) (hdeg : g.natDegree = 0) :
    g ∣ f ^ 0 ∧ g ∣ (derivative f) ^ 0 ∧ g ∣ (derivative (derivative f)) ^ 0 := by
  rw [hg.natDegree_eq_zero.mp hdeg]
  exact ⟨one_dvd _, one_dvd _, one_dvd _⟩
