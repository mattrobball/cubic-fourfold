module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import HodgeAtoms.Nodes.def.projective_variety
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.CategoryTheory.Sites.Units

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle HomologicalComplex
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The projectivity, invertibility and evaluation data for the analytified standard twist. -/
@[blueprint "standard_projective_bundle_data"]
theorem standard_projective_bundle_data (m : ℕ) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      fun d => MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift ℤ) d
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    let Y : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension m Y.hom := projective_space_smooth_relative_dimension m
    let P : Type := ComplexPoint Y
    let X : TopCat.{0} := TopCat.of P
    let a : X ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology P) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
    let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P
    let Ostar := (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) P)
    let φ_comm := Classical.choose (exists_pointwiseEvaluationSheafMorphism Y m)
    let φ : Y.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left)
          (Opens.grothendieckTopology P)).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj O) :=
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm
    letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ
    let projMap : Y.left ⟶ Proj 𝒜 :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj 𝒜))
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    «def.projective_variety» Y.left Y.hom ∧
TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) O1_alg ∧
      (∀ z : P, a z = Point.underlying (Point.map (𝟙 Y) z)) ∧
      (∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : P) (hz : a z ∈ V),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
          (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z)) := by
  intro 𝒜 Y P X a O Ostar φ_comm φ projMap O1_proj O1_alg
  obtain ⟨hproj, hInv, ha, hφ, _⟩ := standard_cocycle m
  exact ⟨hproj, hInv, ha, hφ⟩

end HodgeAtoms
