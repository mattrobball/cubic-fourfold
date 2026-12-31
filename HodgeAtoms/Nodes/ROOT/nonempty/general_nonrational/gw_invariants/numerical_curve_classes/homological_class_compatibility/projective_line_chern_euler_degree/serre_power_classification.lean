module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification.picard_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification.serre_power_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists_public.projMvPolynomialOver

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Every invertible sheaf on `Proj ℂ[X₀, X₁]` has Picard class the power of `[O(1)]` given by
its Euler-characteristic degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification"]
theorem projectiveLineSerre_power_classification :
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      HodgeAtoms.projMvPolynomialOver ℂ 1
    ∀ L : InvertibleSheaf P,
      LineBundleClass.mk L =
      LineBundleClass.mk (projectiveLineSerreTwist 1) ^ InvertibleSheaf.eulerDegree ℂ L := by
  intro P L
  letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    HodgeAtoms.projMvPolynomialOver ℂ 1
  obtain ⟨n, hn⟩ := projectiveLineSerre_class_generated L
  have hnDegree := projectiveLineSerre_power_degree n
  have hdegree : InvertibleSheaf.eulerDegree ℂ L = n := by
    have h := congrArg (LineBundleClass.eulerDegree ℂ) hn
    rw [LineBundleClass.eulerDegree_mk] at h
    exact h.trans hnDegree
  exact hn.trans (congrArg (fun m : ℤ =>
    LineBundleClass.mk (projectiveLineSerreTwist 1) ^ m) hdegree.symm)

end HodgeAtoms

end
