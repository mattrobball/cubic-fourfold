module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.line_bundle_class_eq_analytic_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.invertible_sheaf_iso_of_analytic_bundle_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a smooth projective complex scheme, algebraic invertible sheaves are isomorphic if
the Yoneda classes of their holomorphic frame extensions agree. Serre's GAGA, § 4, no. 20,
Proposition 16, gives injectivity for the corresponding rank-one frame torsors. -/
@[blueprint "algebraic_line_bundle_transition_class_injective"]
theorem algebraicLineBundle_iso_of_transitionClass_eq
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d
    letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M).1 d
    lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L).Fiber =
      lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y M).Fiber →
    Nonempty (L.obj ≅ M.obj) := by
  intro hClass
  letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y M).1 d
  obtain ⟨φ, hφ⟩ := lineBundleClass_eq_analyticBundleIso Y d L M hClass
  exact invertibleSheaf_iso_of_analyticBundleIso Y d L M φ hφ

end HodgeAtoms
