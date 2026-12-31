module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients

public section

namespace HodgeAtoms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- The iterated action of a real de Rham class on complex de Rham cohomology. -/
@[blueprint "complexified_de_rham_wedge_power"]
noncomputable def complexifiedDeRhamWedgePower (p q : ℕ)
    (a : TauCeti.deRhamCohomology I M p) (k : ℕ) :
    TauCeti.complexDeRhamCohomology I M q →ₗ[ℂ]
      TauCeti.complexDeRhamCohomology I M (p * k + q) :=
  match k with
  | 0 =>
    (LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology I M)
      (Nat.zero_add q).symm).toLinearMap
  | k + 1 =>
    let degree : p + (p * k + q) = p * (k + 1) + q := by
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm p (p * k)]
    let reindex := LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology I M) degree
    reindex.toLinearMap.comp
      ((complexifiedDeRhamWedge p (p * k + q) a).comp
        (complexifiedDeRhamWedgePower p q a k))

end HodgeAtoms
