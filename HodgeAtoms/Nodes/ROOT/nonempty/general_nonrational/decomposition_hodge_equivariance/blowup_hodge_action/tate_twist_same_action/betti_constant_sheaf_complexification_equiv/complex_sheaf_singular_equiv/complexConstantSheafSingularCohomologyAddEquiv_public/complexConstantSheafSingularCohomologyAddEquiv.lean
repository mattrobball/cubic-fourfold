module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison_map_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.complexConstantSheafSingularCohomologyAddEquiv

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace HodgeAtoms.TwistInvariance

attribute [local instance] _root_.HodgeAtoms.TwistInvariance.sheafForgetAdditive

attribute [local instance] _root_.HodgeAtoms.TwistInvariance.globalSections_globalSections_additive

/- The Tau Ceti comparison is `singularHeadComparison` followed by the cochain-model
and ULift identifications; the head construction lives only there. -/
@[blueprint "HodgeAtoms.TwistInvariance.complexConstantSheafSingularCohomologyAddEquiv"]
noncomputable def complexConstantSheafSingularCohomologyAddEquiv
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    H^n(X; ℂ) ≃+
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift ℂ)) ℂ
        (ModuleCat.of ℂ (ULift ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint X))) :=
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let eULiftC :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
  (singularHeadComparison ℂ X n).trans
    ((cochainModelComparison ℂ T n).toLinearEquiv.trans eULiftC).toAddEquiv

/-- The augmentation comparison is compatible with complex scalar multiplication. -/
@[blueprint "HodgeAtoms.TwistInvariance.complexConstantSheafSingularCohomologyAddEquiv_map_smul"]
theorem complexConstantSheafSingularCohomologyAddEquiv_map_smul
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (z : ℂ) (x : H^n(X; ℂ)) :
    complexConstantSheafSingularCohomologyAddEquiv X n (z • x) =
      z • complexConstantSheafSingularCohomologyAddEquiv X n x := by
  -- Decomposed proof: head equiv is `singularHeadComparison` (its smul is the
  -- child lemma `singularHeadComparison_map_smul`); the tail is a `LinearEquiv`.
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let eULiftC :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
  let L := (cochainModelComparison ℂ T n).toLinearEquiv.trans eULiftC
  have hExpand : complexConstantSheafSingularCohomologyAddEquiv X n =
      (singularHeadComparison ℂ X n).trans L.toAddEquiv := by
    rfl
  rw [hExpand]
  calc L (singularHeadComparison ℂ X n (z • x))
      = L (z • singularHeadComparison ℂ X n x) := by
        rw [singularHeadComparison_map_smul X n z x]
    _ = z • L (singularHeadComparison ℂ X n x) := L.map_smul z _


end HodgeAtoms.TwistInvariance

end
