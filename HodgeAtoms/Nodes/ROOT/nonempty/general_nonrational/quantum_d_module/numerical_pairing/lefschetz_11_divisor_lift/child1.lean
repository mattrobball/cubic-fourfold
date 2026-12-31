module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf

@[expose] public section

open CategoryTheory TopologicalSpace

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped Manifold ContDiff

/-- Rational-coefficient compatibility for the canonical singular-to-constant-sheaf comparison.
The integral singular-to-sheaf map is followed by the canonical change-of-universe equivalence
`Abelian.Ext.chgUniv` to the analytic cohomology carrier used by Hodge classes. The resulting
square commutes with the coefficient map `ℤ → ℚ` on sheaf cohomology and with
`HodgeAtoms.integralCoefficientMap` on singular cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1"]
theorem rationalSheafSingularCoefficientCompatibility
    (X : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ)) (n : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    [T2Space (AlgebraicGeometry.ComplexPoint X)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint X)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint X)] (k : ℕ) :
    let dimensionExists := existsSmoothRelativeDimension X
    let relativeDimension := Classical.choose dimensionExists
    letI : AlgebraicGeometry.SmoothOfRelativeDimension relativeDimension X.hom :=
      Classical.choice (Classical.choose_spec dimensionExists)
    letI : HasExt.{0}
        (TopCat.Sheaf AddCommGrpCat.{0}
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))) :=
      inferInstance
    let eZ : Abelian.Ext.{0}
        ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
          (AddCommGrpCat.of (ULift ℤ)))
        ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
          (AddCommGrpCat.of ℤ)) k ≃
      Abelian.Ext.{0}
        ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
          (AddCommGrpCat.of (ULift ℤ)))
        ((TopCat.Sheaf.constantFunctor
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
          (AddCommGrpCat.of ℤ)) k :=
      Abelian.Ext.chgUniv
    ∃! eQ :
      ((TopCat.Sheaf.constantFunctor
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)).H k ≃ₗ[ℚ]
      ((TopCat.of (AlgebraicGeometry.ComplexPoint X)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k),
    ∀ x : AlgebraicTopology.Singular.Cohomology ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k,
      eQ ((CategoryTheory.Sheaf.H.map
        ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).map
          (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) k
        (eZ (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology relativeDimension
          (AlgebraicGeometry.ComplexPoint X) k x)))) =
      ((HodgeAtoms.integralCoefficientMap
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom
        ((HodgeAtoms.cochainModelComparison ℤ
          (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom x)) := by
  let dimensionExists := existsSmoothRelativeDimension X
  let relativeDimension := Classical.choose dimensionExists
  letI : AlgebraicGeometry.SmoothOfRelativeDimension relativeDimension X.hom :=
    Classical.choice (Classical.choose_spec dimensionExists)
  exact rationalSheafSingularCoefficientCompatibilityAtRelativeDimension
    X relativeDimension k
