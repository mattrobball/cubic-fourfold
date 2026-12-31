module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power

public section
open scoped TensorProduct

namespace HodgeAtoms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- On a pure tensor, the scalar-extended wedge acts on the real class. -/
theorem complexifiedDeRhamWedge_tmul (p q : ℕ) (a : TauCeti.deRhamCohomology I M p)
    (z : ℂ) (b : TauCeti.deRhamCohomology I M q) :
    complexifiedDeRhamWedge p q a
      (TauCeti.complexDeRhamCohomology.complexificationEquiv I q (z ⊗ₜ[ℝ] b)) =
    z • TauCeti.complexDeRhamCohomology.ofReal I (p + q)
      (TauCeti.deRhamCohomology.wedge I M p q a b) := by
  simp only [complexifiedDeRhamWedge, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, TensorProduct.mk_apply]
  rw [map_smul, TauCeti.complexDeRhamCohomology.complexificationEquiv_tmul, one_smul]

/-- The zero and successor equations for iterated scalar-extended wedge on a class. -/
theorem complexifiedDeRhamWedgePower_apply (p q : ℕ) (a : TauCeti.deRhamCohomology I M p)
    (b : TauCeti.complexDeRhamCohomology I M q) :
    complexifiedDeRhamWedgePower p q a 0 b =
      LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology I M)
        (Nat.zero_add q).symm b ∧
    ∀ k, complexifiedDeRhamWedgePower p q a (k + 1) b =
      LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology I M)
        (show p + (p * k + q) = p * (k + 1) + q by
          rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm p (p * k)])
        (complexifiedDeRhamWedge p (p * k + q) a (complexifiedDeRhamWedgePower p q a k b)) := by
  constructor
  · simp only [complexifiedDeRhamWedgePower, LinearEquiv.coe_toLinearMap]
  · intro k
    simp only [complexifiedDeRhamWedgePower, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

end HodgeAtoms
