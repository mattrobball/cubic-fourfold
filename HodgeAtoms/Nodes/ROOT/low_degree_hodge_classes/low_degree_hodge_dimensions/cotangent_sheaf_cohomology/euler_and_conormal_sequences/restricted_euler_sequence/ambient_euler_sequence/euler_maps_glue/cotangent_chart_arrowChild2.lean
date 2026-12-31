module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- On the standard chart `Uⱼ`, the unit sheaf of `𝒪_{Uⱼ}` equals the image of the unit sheaf of the over-site under `Scheme.Modules.overEquiv`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.child2"]
theorem chartUnitEq (j : Fin 6) :
    SheafOfModules.unit ((Proj.basicOpen A (MvPolynomial.X j) : Scheme).ringCatSheaf) =
      (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj
        (SheafOfModules.unit
          (Sheaf.over (Proj A).ringCatSheaf (Proj.basicOpen A (MvPolynomial.X j)))) := by
  rfl

end
