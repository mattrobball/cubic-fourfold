module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The complex first Chern class of the dual of a line bundle `M ≅ L` is minus that of `L`. -/
@[blueprint "complex_first_chern_dual_of_iso"]
theorem algebraicLineBundleComplexFirstChern_dual_of_iso
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)]
    (L M : InvertibleSheaf Y.left) (e : M.obj ≅ L.obj) :
    algebraicLineBundleComplexFirstChern Y (InvertibleSheaf.dual M) =
      -algebraicLineBundleComplexFirstChern Y L := by
  have e' : M ≅ L := (SheafOfModules.isInvertible _).isoMk e
  rw [algebraicLineBundleComplexFirstChern_eq_neg_complexification Y d,
    algebraicLineBundleComplexFirstChern_eq_neg_complexification Y d,
    algebraicLineBundleFirstChernClass_dual,
    algebraicLineBundleFirstChernClass_eq_of_iso Y d e']
  refine congrArg Neg.neg ?_
  erw [map_neg, map_neg, map_neg, map_neg, map_neg]

end HodgeAtoms
