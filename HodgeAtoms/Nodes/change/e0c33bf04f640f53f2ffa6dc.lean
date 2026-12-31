module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc.child1
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff Simplicial

namespace HodgeAtoms

/-- For a smooth connected projective complex variety Y and an ample line bundle A on Y, the
real polarization class is the image of the integral singular first Chern class c1(A) under
coefficient inclusion Z to R in H^2(Y(C), R), where Y(C) has the analytic topology. Use the
existing integralFirstChernClass provider for c1(A); this concept supplies the
ample-line-bundle polarization and its real coefficient realization without redefining c1. -/
@[blueprint "change.e0c33bf04f640f53f2ffa6dc"]
noncomputable def realPolarizationClass
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (_hA : HodgeAtoms.IsAmple Y.scheme A) :
    AlgebraicTopology.Singular.Cohomology ℝ (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) 2 := by
  classical
  let X : Over (Spec ↧ℂ) := Y.over
  let Z := generalAnalyticLineBundle X A
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible A.obj
  let g : ∀ i j : t.I, Γ(X.left, t.X i ⊓ t.X j)ˣ := fun i j =>
    (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul A.obj
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose
  have hhol : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
    apply generalAnalyticLineBundle_holomorphic_gluing X d t.I t.X
      (fun i j => (g i j : Γ(X.left, t.X i ⊓ t.X j))) Z
    · intro i
      simp only [Z, generalAnalyticLineBundle_eq]
      rfl
    · intro i j z
      simp only [Z, generalAnalyticLineBundle_eq]
      rfl
  letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := hhol
  letI : SecondCountableTopology (ComplexPoint X) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology X
  let c1 : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2 :=
    HodgeAtoms.integralFirstChernClass d (ComplexPoint X) Z.Fiber
  exact HodgeAtoms.singularCohomologyChangeOfCoefficientsIntToReal
    (TopCat.of (ComplexPoint X)) 2 c1

end HodgeAtoms
