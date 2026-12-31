module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import TauCeti.Topology.Algebra.Module.FiniteDimension

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- If a line bundle is isomorphic to the pullback of another along a morphism of smooth complex
schemes, then the rational image of its first Chern class is the pullback of the rational image of
the other first Chern class. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.exceptional_class_pullback"]
theorem integralToRational_firstChernClass_of_iso_pullback
    (X Y : Over (Spec (CommRingCat.of ℂ))) (e d : ℕ)
    [SmoothOfRelativeDimension e X.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (f : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (h : Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj ≅ M.obj)) :
    integralToRationalCohomology (TopCat.of (ComplexPoint X)) 2
        (algebraicLineBundleFirstChernClass X e M) =
      cohomologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap f))
        (integralToRationalCohomology (TopCat.of (ComplexPoint Y)) 2
          (algebraicLineBundleFirstChernClass Y d L)) := by
  rw [← algebraicLineBundleFirstChernClass_of_iso X e h,
    ← algebraicLineBundleFirstChernClass_pullback X Y e d f L]
  apply (cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 2).toLinearEquiv.injective
  have hn := rationalCochainModelComparison_naturality 2 (TopCat.ofHom (Point.continuousMap f))
    (integralToRationalCohomology (TopCat.of (ComplexPoint Y)) 2
      (algebraicLineBundleFirstChernClass Y d L))
  refine Eq.trans ?_ hn.symm
  rw [integralToRationalCohomology_apply, integralToRationalCohomology_apply]
  refine (Iso.inv_hom_id_apply (cochainModelComparison ℚ (TopCat.of (ComplexPoint X)) 2) _).trans ?_
  have hc := Iso.inv_hom_id_apply (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) 2)
    ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
        (algebraicLineBundleFirstChernClass Y d L)))
  have hm := congrArg (fun x => TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom (Point.continuousMap f)) 2 x) hc
  exact (integralCoefficientMap_cochainModelComparison_natural 2
    (TopCat.ofHom (Point.continuousMap f)) (algebraicLineBundleFirstChernClass Y d L)).trans
      hm.symm

end HodgeAtoms
