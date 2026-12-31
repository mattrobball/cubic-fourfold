module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.complex_point_surjective_dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.equal_dimension_function_field_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_fiber_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.GDelta.MetrizableSpace
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Defs

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Let `A` and `B` be smooth connected projective varieties over `ℂ` of the same complex
dimension `k`, and let `g : A ⟶ B` be a morphism over `ℂ` whose induced map on complex points is surjective. The induced extension of
function fields is finite; write `e` for its degree. The canonical map on complex points sends the
integral fundamental class of the complex orientation on `A(ℂ)` to `e` times the corresponding
class on `B(ℂ)` in integral singular homology. In particular, the same identity holds in rational
singular homology: applying the existing coefficient-change map
`(generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1` from integral to rational
singular homology to both sides, the rational pushforward sends the rational image of `[A]` to
`(e : ℚ)` times the rational image of `[B]`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class"]
theorem generic_degree_fundamental_class
    (k : ℕ)
    (A B : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left]
    [AlgebraicGeometry.IsIntegral B.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension k A.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension k B.hom]
    [AlgebraicGeometry.IsProjective A.hom]
    [AlgebraicGeometry.IsProjective B.hom]
    (g : A ⟶ B)
    (hsurj : Function.Surjective (AlgebraicGeometry.Point.continuousMap g)) :
    ∃ hdom : AlgebraicGeometry.IsDominant g.left,
      letI : AlgebraicGeometry.IsDominant g.left := hdom
      ∃ e : ℕ,
        finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e ∧
        AlgebraicTopology.Singular.homologyMap ℤ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map g)
            (Classical.choose
              (ExistsUnique.exists
                (analytic_manifold_orientation_fundamental_class k A).2.2.2)) =
          e • Classical.choose
            (ExistsUnique.exists
              (analytic_manifold_orientation_fundamental_class k B).2.2.2) ∧
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (AlgebraicGeometry.complexAnalytification.map g)
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 _ (2 * k)
              (Classical.choose
                (ExistsUnique.exists
                  (analytic_manifold_orientation_fundamental_class k A).2.2.2))) =
          (e : ℚ) • ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 _ (2 * k)
            (Classical.choose
              (ExistsUnique.exists
                (analytic_manifold_orientation_fundamental_class k B).2.2.2))) := by
  classical
  have hdom : AlgebraicGeometry.IsDominant g.left := complexPoint_surjective_isDominant g hsurj
  refine ⟨hdom, ?_⟩
  have : AlgebraicGeometry.IsDominant g.left := hdom
  obtain ⟨e, he⟩ := functionField_finite_of_isDominant k A B g
  obtain ⟨y, hcard, hreg⟩ := exists_regular_fiber_of_generic_degree k A B g e he
  have hint : AlgebraicTopology.Singular.homologyMap ℤ (2 * k)
      (AlgebraicGeometry.complexAnalytification.map g)
      (Classical.choose
        (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class k A).2.2.2)) =
      e • Classical.choose
        (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class k B).2.2.2) :=
    holomorphic_regular_fiber_pushforward k A B g y e hcard hreg
  refine ⟨e, he, hint, ?_⟩
  have hnat := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.2.2.1
    _ _ (AlgebraicGeometry.complexAnalytification.map g) (2 * k)
    (Classical.choose
      (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k A).2.2.2))
  rw [← hnat, hint]
  refine (map_nsmul ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 _ (2 * k))
    e _).trans ?_
  exact (Nat.cast_smul_eq_nsmul ℚ e _).symm

end HodgeAtoms
