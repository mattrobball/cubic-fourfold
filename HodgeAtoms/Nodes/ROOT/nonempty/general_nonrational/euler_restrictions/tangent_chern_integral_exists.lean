module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.actual_tangent_first_chern_class_tc
public import TauCeti.AlgebraicTopology.Singular.Contractible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- The integral class inside `actualTangentFirstChernClassTC` equals that of `tangentFirstChernClass`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_integral_exists"]
theorem tangent_chern_integral_exists (Y : SmoothProjectiveComplexVariety) :
    HodgeAtoms.actualTangentFirstChernClassTC Y (TopologicalSpace.dim Y.over.left) =
      (HomologicalComplex.homologyMapIso
        (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).inv
        (HodgeAtoms.complexIntegralClass (TopCat.of (ComplexPoint Y.over)) 2
          ((HodgeAtoms.tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1)) := by
  rw [actualTangentFirstChernClassTC.eq_def, tangentFirstChernClass.eq_def]
  dsimp only
  -- Compare the integral classes before applying either coefficient map.
  apply congrArg (fun c : Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y.over)) 2 =>
    (HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y.over))).1 2).inv
      (complexIntegralClass (TopCat.of (ComplexPoint Y.over)) 2 c))
  rw [algebraicVectorBundleFirstChernClass_def]
  let _ : SecondCountableTopology (ComplexPoint Y.over) :=
    @ComplexPoint.secondCountableTopology Y.over _ _
      (SmoothOfRelativeDimension.smooth (TopologicalSpace.dim Y.over.left) Y.over.hom)
  apply algebraicLineBundleFirstChernClass_of_iso
  let _ : Y.over.left.Over (Spec ↧ℂ) := ⟨Y.over.hom⟩
  let _ : Smooth (Y.over.left ↘ Spec ↧ℂ) :=
    SmoothOfRelativeDimension.smooth (TopologicalSpace.dim Y.over.left) Y.over.hom
  rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ Y.over.left]
  exact (determinant_tangent_iso_dual_canonical Y.over (TopologicalSpace.dim Y.over.left)).1

end HodgeAtoms
