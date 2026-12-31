module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.resultant_monic_map
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

public section

open Polynomial

/-- If a ring map `ev : S → K` to a field sends the monic polynomials `p` and `q` to `T^a` and
to `(T - c)^b` with `c ≠ 0`, then the resultant of `p` and `q` is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.resultant_of_specialization"]
theorem HodgeAtoms.resultant_ne_zero_of_specialization
    {S K : Type*} [CommRing S] [Field K] (ev : S →+* K)
    {p q : S[X]} (hp : p.Monic) (hq : q.Monic) {a b : ℕ} {c : K} (hc : c ≠ 0)
    (hpe : p.map ev = X ^ a) (hqe : q.map ev = (X - C c) ^ b) :
    Polynomial.resultant p q ≠ 0 := by
  intro h
  obtain ⟨-, -, hres⟩ := HodgeAtoms.resultant_monic_map ev hp hq
  rw [h, map_zero, hpe, hqe, natDegree_X_pow, resultant_X_pow_left _ _ _ le_rfl] at hres
  have hc0 : ((X - C c) ^ b).coeff 0 = (-c) ^ b := by
    simp [coeff_zero_eq_eval_zero]
  rw [hc0] at hres
  exact pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr hc)) hres.symm
