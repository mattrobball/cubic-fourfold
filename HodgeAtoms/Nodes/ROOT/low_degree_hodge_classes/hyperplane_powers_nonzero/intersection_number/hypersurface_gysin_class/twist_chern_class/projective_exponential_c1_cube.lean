module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.MvPolynomial
public import Oka.Topology.Sheaves.Cohomology.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On complex projective five-space, the exponential-sequence connecting map sends the
transition class of the third Serre twist to three times the class of the first twist. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_exponential_c1_cube"]
theorem projective_exponential_c1_cube :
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
    letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
    letI : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
    letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    letI : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
    let P := ComplexPoint P5
    -- `exponentialChernClass` is `Sheaf.H.δ` of `lineBundleClass`: δ_P([L₃]) = 3 δ_P([L₁]).
    exponentialChernClass 5 P L3.Fiber = 3 • exponentialChernClass 5 P L1.Fiber := by
  intro A P5 e F1 F3 O1 O3 L1 L3 I P
  let : SmoothOfRelativeDimension 5 P5.hom := projective_space_smooth_relative_dimension 5
  let : T2Space P := inferInstance
  let : SecondCountableTopology P :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) P
  let : IsManifold I ω P := inferInstance
  let : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
  let : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
  let : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
  let : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
  let toScalar := ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)
  let L12 := (TauCeti.FiniteRankBundleCore.tensor
    (lineBundleFiniteRankCore ℂ L1.Fiber) (lineBundleFiniteRankCore ℂ L1.Fiber)).core.congrModel
      toScalar
  let : TopologicalSpace L12.TotalSpace := VectorBundleCore.toTopologicalSpace L12
  let : L12.IsContMDiff I ω := tensorLineBundleCore_isHolomorphic
    (X := P) (d := 5) L1.Fiber L1.Fiber
  let L123 := (TauCeti.FiniteRankBundleCore.tensor
    (lineBundleFiniteRankCore ℂ L12.Fiber) (lineBundleFiniteRankCore ℂ L1.Fiber)).core.congrModel
      toScalar
  let : TopologicalSpace L123.TotalSpace := VectorBundleCore.toTopologicalSpace L123
  let : L123.IsContMDiff I ω := tensorLineBundleCore_isHolomorphic
    (X := P) (d := 5) L12.Fiber L1.Fiber
  have hIso : lineBundleClass 5 P L3.Fiber = lineBundleClass 5 P L123.Fiber := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, g, hg, _, _⟩ := projective_twist_cube e
    let φ (x : P) : L3.Fiber x ≃L[ℂ] L123.Fiber x := by
      let gx : ℂ ≃ₗ[ℂ] ℂ := g x
      exact gx.toContinuousLinearEquiv
    exact isomorphism_invariance 5 P L3.Fiber L123.Fiber φ hg
  have hSquare : lineBundleClass 5 P L12.Fiber =
      lineBundleClass 5 P L1.Fiber + lineBundleClass 5 P L1.Fiber :=
    tensor_additivity 5 P L1.Fiber L1.Fiber
  have hCube : lineBundleClass 5 P L123.Fiber =
      lineBundleClass 5 P L12.Fiber + lineBundleClass 5 P L1.Fiber :=
    tensor_additivity 5 P L12.Fiber L1.Fiber
  have hClass : lineBundleClass 5 P L3.Fiber = 3 • lineBundleClass 5 P L1.Fiber := by
    rw [hIso, hCube, hSquare]
    abel
  unfold exponentialChernClass
  rw [hClass]
  exact map_nsmul (Sheaf.H.δ.{0} (exponentialSequence_shortExact 5 P) 1 2 rfl)
    3 (lineBundleClass 5 P L1.Fiber)

end HodgeAtoms
