module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_unit
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

public section
namespace HodgeAtoms

/-- Two elements of a paired subalgebra that are nilpotent perturbations
of the same invertible scalar have paired inverses in the subalgebra. -/
theorem bigJFixed_match_unit {K R S : Type*} [CommRing K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (A : Subalgebra K (R × S)) (c : K) (hc : IsUnit c)
    (r : R) (s : S) (hrs : (r, s) ∈ A)
    (hr : IsNilpotent (r - algebraMap K R c)) (hs : IsNilpotent (s - algebraMap K S c)) :
    ∃ (x : Rˣ) (y : Sˣ), ↑x = r ∧ ↑y = s ∧ (↑x⁻¹, ↑y⁻¹) ∈ A := by
  let x := Units.map (algebraMap K R).toMonoidHom hc.unit
  let y := Units.map (algebraMap K S).toMonoidHom hc.unit
  exact bigJFixed_pair_unit A.toSubring x y r s (A.algebraMap_mem c)
    (A.algebraMap_mem (↑hc.unit⁻¹ : K)) hrs hr hs
    (Algebra.commute_algebraMap_right c _) (Algebra.commute_algebraMap_right c _)

end HodgeAtoms
