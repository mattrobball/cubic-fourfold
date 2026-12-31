module

public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.birational_degree_one_of_functionFieldMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A complex scheme isomorphism preserves the rational fundamental class. -/
theorem rationalFundamentalClass_map_iso
    (N : ℕ) (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    [SmoothOfRelativeDimension N X.hom] [SmoothOfRelativeDimension N Y.hom]
    (e : X ≅ Y) :
    homologyMap ℚ (2 * N) (complexAnalytification.map e.hom) (rationalFundamentalClass N X) =
      rationalFundamentalClass N Y := by
  let f := complexAnalytification.map e.hom
  have hSurj : Function.Surjective (Point.continuousMap e.hom) := by
    change Function.Surjective f.hom
    intro y
    refine ⟨(complexAnalytification.map e.inv).hom y, ?_⟩
    have hcomp : complexAnalytification.map e.inv ≫ f =
        𝟙 (complexAnalytification.obj Y) := by
      dsimp only [f]
      rw [← complexAnalytification.map_comp, e.inv_hom_id, complexAnalytification.map_id]
    exact congrArg (fun g => g.hom y) hcomp
  obtain ⟨hDom, d, hDegree, _, hRat⟩ :=
    generic_degree_fundamental_class N X Y e.hom hSurj
  let : IsDominant e.hom.left := hDom
  have hDegreeOne := birational_degree_one_of_functionFieldMapIso ℂ e.hom.left inferInstance
  have hd : d = 1 := Option.some.inj (hDegree.symm.trans hDegreeOne)
  rw [hd, Nat.cast_one, one_smul] at hRat
  exact hRat

/-- The rational fundamental class is the coefficient change of the integral class from
the analytic orientation theorem. -/
theorem rationalFundamentalClass_eq_analytic_orientation
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] :
    rationalFundamentalClass N Y =
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y)) (2 * N)
        (Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class N Y).2.2.2)) := by
  rfl

end HodgeAtoms
