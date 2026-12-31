module

public meta import HodgeAtoms.Blueprint.Attr











public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms


/-- The algebraic core is holomorphic on every smooth constant-dimensional
source mapping to the base, including each local constant-dimensional piece of
a smooth base. The first component records the core itself when the base has
one dimension; the second records the actual pullback bundle on every piece. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic"]
theorem algebraicLineBundleCore_isHolomorphic
    (Y : Over (Spec ↧ℂ)) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (∀ (d : ℕ) [SmoothOfRelativeDimension d Y.hom],
      (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω) ∧
    (∀ (X : Over (Spec ↧ℂ)) (f : X ⟶ Y) (d : ℕ)
      [SmoothOfRelativeDimension d X.hom],
      ContMDiffVectorBundle ω ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
        *ᵖ (generalAnalyticLineBundle Y L).Fiber) 𝓘(ℂ, Fin d → ℂ)) := by
  constructor
  · intro d _
    classical
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ := fun i j =>
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul L.obj
        (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
          (infLERight (t.X i) (t.X j))).exists.choose
    let Z := generalAnalyticLineBundle Y L
    apply generalAnalyticLineBundle_holomorphic_gluing Y d t.I t.X
      (fun i j => (g i j : Γ(Y.left, t.X i ⊓ t.X j))) Z
    · intro i
      simp only [Z, generalAnalyticLineBundle_eq]
      rfl
    · intro i j z
      simp only [Z, generalAnalyticLineBundle_eq]
      rfl
  · intro X f d _
    classical
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ := fun i j =>
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul L.obj
        (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
          (infLERight (t.X i) (t.X j))).exists.choose
    apply generalAnalyticLineBundle_holomorphic_restriction X Y f d t.I t.X
      (fun i j => (g i j : Γ(Y.left, t.X i ⊓ t.X j))) (generalAnalyticLineBundle Y L)
    · intro i
      rw [generalAnalyticLineBundle_eq]
      rfl
    · intro i j z
      rw [generalAnalyticLineBundle_eq]
      rfl

end HodgeAtoms
