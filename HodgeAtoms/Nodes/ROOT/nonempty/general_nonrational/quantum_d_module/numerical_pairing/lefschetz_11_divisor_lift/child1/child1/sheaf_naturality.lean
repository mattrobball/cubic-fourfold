module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.hypercohomology_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_cochain_coefficient_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_hypercohomology_cochain_map_compatibility

@[expose] public section
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

/-- The canonical rational sheaf/singular comparison commutes with the integral comparison
and the change of coefficients. -/
@[blueprint "integral_rational_sheaf_comparison_naturality"]
theorem integralRationalSheafComparisonNaturality
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (n : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension n X.hom]
    [T2Space (AlgebraicGeometry.ComplexPoint X)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint X)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint X)]
    [∀ U : Opens (AlgebraicGeometry.ComplexPoint X), ParacompactSpace U]
    (k : ℕ) (x : AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k) :
    letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0}
      (TopCat.of (AlgebraicGeometry.ComplexPoint X))) := inferInstance
    AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X k
      ((CategoryTheory.Sheaf.H.map
        ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).map
          (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) k
        (Abelian.Ext.chgUniv (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology n
          (AlgebraicGeometry.ComplexPoint X) k x)))) =
    HodgeAtoms.integralToRationalCohomology
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k x := by
  let T := TopCat.of (AlgebraicGeometry.ComplexPoint X)
  letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} T) := inferInstance
  have hsquare := (sheafCochainCoefficientSquare T).2
  have hraw := integralRationalSheafComparisonHypercohomology T k
    (HodgeAtoms.integralToRationalSheafCochainPresheafMap T) (fun _ _ _ => rfl)
  have hrawx := congrArg (fun f => f x) hraw
  dsimp [T] at hrawx
  have hsheaf := sheafHypercohomologyCochainMapCompatibility X n k
    (HodgeAtoms.integralToRationalSheafCochainPresheafMap T) (fun _ _ _ => rfl) hsquare x
  rw [AlgebraicGeometry.ComplexPoint.coe_rationalCohomologyLinearEquivSingularCohomology]
  rw [AlgebraicGeometry.ComplexPoint.rationalCohomologyAddEquivSingularCohomology]
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, hsheaf]
  convert hrawx using 1
