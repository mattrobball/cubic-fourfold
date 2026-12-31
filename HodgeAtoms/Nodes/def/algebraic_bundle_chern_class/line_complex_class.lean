module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The complex image of the exponential-sequence first Chern class of an invertible sheaf is the
negative of the complex class defined by the Thom class of its topological line bundle. -/
@[blueprint "algebraic_bundle_chern_class.line_complex_class"]
theorem complexIntegralClass_algebraicLineBundleFirstChernClass
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] (L : InvertibleSheaf Y.left) :
    complexIntegralClass (TopCat.of (ComplexPoint Y)) 2 (algebraicLineBundleFirstChernClass Y d L) =
      -algebraicLineBundleComplexFirstChern Y L := by
  have h := algebraicLineBundleComplexFirstChern_eq_neg_complexification Y d L
  exact (neg_neg _).symm.trans (congrArg Neg.neg h).symm

end HodgeAtoms
