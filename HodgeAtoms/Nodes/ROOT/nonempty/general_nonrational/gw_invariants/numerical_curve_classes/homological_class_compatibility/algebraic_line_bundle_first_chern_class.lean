module

public meta import HodgeAtoms.Blueprint.Attr











public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.AlgebraicTopology.Singular.Reduced
@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class"]
noncomputable def algebraicLineBundleFirstChernClass
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 := by
  classical
  let Z := generalAnalyticLineBundle Y L
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ := fun i j =>
    (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul L.obj
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose
  have hhol : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
    apply generalAnalyticLineBundle_holomorphic_gluing Y d t.I t.X
      (fun i j => (g i j : Γ(Y.left, t.X i ⊓ t.X j))) Z
    · intro i
      simp only [Z, generalAnalyticLineBundle_eq]
      rfl
    · intro i j z
      simp only [Z, generalAnalyticLineBundle_eq]
      rfl
  letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := hhol
  exact integralFirstChernClass d (ComplexPoint Y) Z.Fiber

end HodgeAtoms
