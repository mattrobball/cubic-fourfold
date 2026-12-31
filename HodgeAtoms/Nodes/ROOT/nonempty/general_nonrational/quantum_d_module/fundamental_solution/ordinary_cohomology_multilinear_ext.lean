module

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Two complex multilinear maps on the complex singular cohomology ring of a smooth projective
complex variety that agree on all tuples coming from rational singular cohomology are equal. -/
theorem ordinaryCohomology_multilinear_ext
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (F G : _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ)
    (h : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      F (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
      G (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x)) :
    F = G := by
  let C := complexDescendantCorrelator Y n (fun _ => 0) 0
  have hC : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      (C + (F - G))
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
      ((descendantCorrelators Y n (fun _ => 0)).2 0 x : ℚ) := by
    intro x
    simp only [add_apply, sub_apply, h x, sub_self, add_zero]
    exact complexDescendantCorrelator_rational Y n (fun _ => 0) 0 x
  have hEq : C + (F - G) = C :=
    (existsUnique_complexDescendantCorrelator Y n (fun _ => 0) 0).unique hC
      (complexDescendantCorrelator_rational Y n (fun _ => 0) 0)
  have hsub : F - G = 0 := by
    have := congrArg (fun M => M - C) hEq
    simpa [add_sub_cancel_left] using this
  exact sub_eq_zero.mp hsub

end HodgeAtoms
