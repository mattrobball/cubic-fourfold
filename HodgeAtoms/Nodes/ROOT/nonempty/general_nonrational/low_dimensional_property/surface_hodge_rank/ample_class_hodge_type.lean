module
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_hodge
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
public import Hironaka.AnalyticSpace.KSpace
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Separation.Sigma
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeAtoms
/-- The hyperplane class of a surface embedding has Hodge type `(1,1)`
and is a rational Hodge class. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.hodge_type"]
theorem ampleHodgeType
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (N : ℕ)
    (i : S.over ⟶ (standardProjectiveO1 N).1) (hI : IsClosedImmersion i.left) :
    letI : SmoothOfRelativeDimension 2 S.over.hom := by
      have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
      rwa [hd] at h
    have hN : IsNoetherian S.scheme := inferInstance
    letI : IsLocallyNoetherian S.over.left :=
      AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
    have hft : LocallyOfFiniteType S.structureMap := inferInstance
    letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
    letI : DecidableEq S.scheme := Classical.decEq S.scheme
    letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
    letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
    letI : IsGrothendieckProjective (S.scheme ↘ Spec ↧ℂ) :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
    letI := hI
    let η := hyperplaneClass S.over i
    let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 2).inv).hom η
    let jη := (complexCoefficients S.analyticPoint 2).1.1 ηU
    (jη ∈ hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 1 1) ∧
    (ηU ∈ HodgeStructure.Pure.hodgeClasses 1
      ((pureHodgeStructureDegree S 1))) := by
  letI : SmoothOfRelativeDimension 2 S.over.hom := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
    rwa [hd] at h
  have hN : IsNoetherian S.scheme := inferInstance
  letI : IsLocallyNoetherian S.over.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
  have hft : LocallyOfFiniteType S.structureMap := inferInstance
  letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
  letI : DecidableEq S.scheme := Classical.decEq S.scheme
  letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
  letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
  letI : IsGrothendieckProjective (S.scheme ↘ Spec ↧ℂ) :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
  letI := hI
  let η := hyperplaneClass S.over i
  let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 2).inv).hom η
  let jη := (complexCoefficients S.analyticPoint 2).1.1 ηU
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of S.analyticPoint))
  letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  haveI hTower : IsScalarTower ℚ ℂ (HC 2) := inferInstance
  haveI : IsProper (standardProjectiveO1 N).1.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule
      (Fin (N + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec N ℂ))
  haveI : IsProper S.over.hom := by
    rw [← Over.w i]
    infer_instance
  letI : SecondCountableTopology S.analyticPoint :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable S.over
  have hSeparated : Scheme.IsSeparated S.scheme := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from S.structureMap]
    infer_instance
  let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
    (standardProjectiveO1 N).2
  have hHyper : η =
      rationalAlgebraicLineBundleFirstChernClass S.over hSeparated L := by
    exact HodgeAtoms.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass S.over i
  have hEtaIntegral :
      η = (integralCoefficientMap (TopCat.of (ComplexPoint S.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint S.over)) 2).hom
          (algebraicLineBundleFirstChernClass S.over 2 L)) := by
    rw [hHyper]
    exact HodgeAtoms.rationalFirstChern_eq_of_constantDimension S.over 2 hSeparated L
  have hReg :
      complexIntegralClass (TopCat.of (ComplexPoint S.over)) 2
        (algebraicLineBundleFirstChernClass S.over 2 L) ∈
        (deRhamClass (E := Fin 2 → ℂ) S.analyticPoint).2 1 1 :=
    HodgeAtoms.exceptional_hyperplane_hodge S.over 2 L
  have hJ :
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint S.over))).1).hom.hom) jη =
      complexIntegralClass (TopCat.of (ComplexPoint S.over)) 2
        (algebraicLineBundleFirstChernClass S.over 2 L) := by
    dsimp only [jη, ηU]
    rw [hEtaIntegral]
    rfl
  have hFirst :
      jη ∈ hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 1 1 := by
    apply (HodgeAtoms.mem_hodgeComponentULift_iff (E := Fin 2 → ℂ)
      S.analyticPoint 1 1 jη).2
    rw [hJ]
    exact hReg
  let d : ℕ := TopologicalSpace.dim S.scheme
  letI : SmoothOfRelativeDimension d S.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.over.hom)
  letI : IsManifold 𝓘(ℂ, Fin d → ℂ) ω S.analyticPoint := inferInstance
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ S.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ S.analyticPoint)
  have hRegDim :
      complexIntegralClass (TopCat.of (ComplexPoint S.over)) 2
        (algebraicLineBundleFirstChernClass S.over d L) ∈
        (deRhamClass (E := Fin d → ℂ) S.analyticPoint).2 1 1 :=
    HodgeAtoms.exceptional_hyperplane_hodge S.over d L
  have hFirstDim :
      jη ∈ hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint 1 1 := by
    apply (HodgeAtoms.mem_hodgeComponentULift_iff (E := Fin d → ℂ)
      S.analyticPoint 1 1 jη).2
    rw [hJ]
    simpa only [d, hd] using hRegDim
  let H := (pureHodgeStructureDegree S 1)
  have hPiece :
      H.piece 1 1 = Submodule.comap
        ((complexCoefficients S.analyticPoint 2).1.1.liftBaseChange ℂ)
        (hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint 1 1) := by
    exact (pureHodgeStructureDegree_piece S 1)
  have hClass : ηU ∈ HodgeStructure.Pure.hodgeClasses 1 H := by
    rw [@HodgeAtoms.pureHodgeClass_eq_inverseImage _ _
      inferInstance inferInstance inferInstance inferInstance inferInstance hTower 1
      ((complexCoefficients S.analyticPoint 2).1.1)
      (hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint 1 1) H hPiece]
    change jη ∈ hodgeComponentULift (E := Fin d → ℂ) S.analyticPoint 1 1
    exact hFirstDim
  have h :
      (jη ∈ hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 1 1) ∧
      (ηU ∈ HodgeStructure.Pure.hodgeClasses 1
        ((pureHodgeStructureDegree S 1))) := by
    exact ⟨hFirst, hClass⟩
  exact h
end HodgeAtoms
