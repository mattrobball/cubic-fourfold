module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_exponential_c1_cube
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import Mathlib.Data.Finsupp.Interval
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The rational singular first Chern class of the third Serre twist on complex projective
five-space is three times that of the first twist. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class"]
theorem twist_chern_class :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let e : Proj A ≅ P5.left := Classical.choose cubicAmbientProjectiveSpaceComparison
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    let F3 : (Proj A).Modules := Proj.twistingSheaf A 3
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F3 :=
      projectiveSpaceTwistInvertible 3
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj F1, inferInstance⟩
    let O3 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj ⟨F3, inferInstance⟩
    let L1 := generalAnalyticLineBundle P5 O1
    let L3 := generalAnalyticLineBundle P5 O3
    let I := 𝓘(ℂ, Fin 5 → ℂ)
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : IsManifold I ω (ComplexPoint P5) := inferInstance
    let P := ComplexPoint P5
    letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
    letI : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
    letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    letI : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
    integralToRationalCohomology (TopCat.of P) 2
        (integralFirstChernClass 5 P L3.Fiber) =
      3 • integralToRationalCohomology (TopCat.of P) 2
        (integralFirstChernClass 5 P L1.Fiber) := by
  obtain hExp := projective_exponential_c1_cube
  dsimp only at hExp
  simp only [integralFirstChernClass, hExp]
  rw [← map_nsmul, ← map_nsmul]
  congr 1
  congr 1
  exact map_nsmul _ 3 _

end HodgeAtoms
