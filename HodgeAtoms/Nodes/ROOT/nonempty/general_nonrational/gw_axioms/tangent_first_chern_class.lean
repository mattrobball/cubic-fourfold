module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-!
# The first Chern class of the tangent bundle
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y` of dimension `d`, let
`ω_Y = Λ^d Ω¹_{Y/ℂ}` be its canonical sheaf and `ω_Y^∨` its dual invertible sheaf.
This definition returns the integral exponential-sequence first Chern class of `ω_Y^∨`,
its image in rational singular cohomology, and its integral Kronecker pairing with
singular homology classes of `Y(ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class"]
noncomputable def tangentFirstChernClass (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom] :
    AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 ×
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) 2 ×
      (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y) →+ ℤ) := by
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    ⟨(ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical Y d).2⟩
  let c : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 :=
    @algebraicLineBundleFirstChernClass Y d _ _
      (@ComplexPoint.secondCountableTopology Y _ _ (SmoothOfRelativeDimension.smooth d Y.hom)) L
  let X := TopCat.of (ComplexPoint Y)
  exact (c, integralToRationalCohomology X 2 c,
    ((X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom c)).hom.toAddMonoidHom.comp
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2).toAddMonoidHom))

end HodgeAtoms
