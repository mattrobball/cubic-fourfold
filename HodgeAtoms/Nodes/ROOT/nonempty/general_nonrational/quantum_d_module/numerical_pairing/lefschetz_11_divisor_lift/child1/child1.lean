module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_naturality
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf

@[expose] public section

open CategoryTheory TopologicalSpace

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped Manifold ContDiff

/-- For each natural number `n` and cohomological degree `k`, let `X` be a smooth integral complex
scheme equipped with a smooth relative-dimension-`n` structure, whose complex points are
Hausdorff, second-countable, and compact. The rational constant-sheaf/singular-cohomology
comparison is the unique `ℚ`-linear equivalence making the coefficient square commute. The
integral side uses the canonical singular-to-sheaf comparison followed by `Abelian.Ext.chgUniv`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1"]
theorem rationalSheafSingularCoefficientCompatibilityAtRelativeDimension
    (X : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ)) (n : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension n X.hom]
    [T2Space (AlgebraicGeometry.ComplexPoint X)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint X)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint X)] (k : ℕ) :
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
        (eZ (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology n
          (AlgebraicGeometry.ComplexPoint X) k x)))) =
      ((HodgeAtoms.integralCoefficientMap
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom
        ((HodgeAtoms.cochainModelComparison ℤ
          (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom x)) := by
  letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0}
      (TopCat.of (AlgebraicGeometry.ComplexPoint X))) := inferInstance
  letI : ∀ U : Opens (AlgebraicGeometry.ComplexPoint X), ParacompactSpace U :=
    fun U => TopologicalSpace.opens_paracompactSpace_of_compact_chartedSpace
      (H := Fin n → ℂ) U
  have existence : ∃ eQ :
      ((TopCat.Sheaf.constantFunctor (TopCat.of (AlgebraicGeometry.ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)).H k ≃ₗ[ℚ]
      ((TopCat.of (AlgebraicGeometry.ComplexPoint X)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k), ∀ x : AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k,
    eQ ((CategoryTheory.Sheaf.H.map
      ((TopCat.Sheaf.constantFunctor
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))).map
        (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) k
      (Abelian.Ext.chgUniv (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology n
        (AlgebraicGeometry.ComplexPoint X) k x)))) =
    ((HodgeAtoms.integralCoefficientMap
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom
      ((HodgeAtoms.cochainModelComparison ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom x)) := by
    refine ⟨(AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X k).trans
      (HodgeAtoms.cochainModelComparison ℚ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).toLinearEquiv, ?_⟩
    intro x
    change (HodgeAtoms.cochainModelComparison ℚ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).hom
      (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X k _) = _
    rw [integralRationalSheafComparisonNaturality X n k x,
      HodgeAtoms.integralRationalModelComparison]
  obtain ⟨e, he⟩ := existence
  refine ⟨e, he, ?_⟩
  intro y hy
  ext a
  obtain ⟨m, hm, x, hx⟩ := HodgeAtoms.exists_integralMultiple_singularCohomology
    (d := n) (AlgebraicGeometry.ComplexPoint X) k (e a)
  have hnonzero : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply (smul_right_injective _ hnonzero)
  have hh : e ((m : ℚ) • a) = e ((CategoryTheory.Sheaf.H.map
      ((TopCat.Sheaf.constantFunctor
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))).map
        (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) k
      (Abelian.Ext.chgUniv (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology n
        (AlgebraicGeometry.ComplexPoint X) k x)))) := by
    rw [map_smul, he, hx]
  have hh' := e.injective hh
  change (m : ℚ) • y a = (m : ℚ) • e a
  rw [← y.map_smul, ← e.map_smul, hh', hy, he]

