module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class.hodge_componentULift_eq_top_of_hodgePiece_eq_top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.hodge_type_range
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- The point class of a closed point on a smooth connected projective surface lies in
`H^{2,2}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class.hodge_type"]
theorem pointClass_hodgeType
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (x : S.scheme) (hx : IsClosed ({x} : Set S.scheme))
    [DecidableEq S.scheme]
    (cx : ↥(cyclesOfDimension S.scheme 0))
    (hcx : (cx : AlgebraicCycle S.scheme ℤ) = Function.locallyFinsuppWithin.single x 1) :
    letI : SmoothOfRelativeDimension 2 S.over.hom := by
      have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
      rwa [hd] at h
    have hN : IsNoetherian S.scheme := inferInstance
    letI : IsLocallyNoetherian S.over.left :=
      AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
    have hft : LocallyOfFiniteType S.structureMap := inferInstance
    letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
    letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
    let η := projectiveCohomologicalClass S.over 2 0
      (TensorProduct.tmul ℤ (1 : ℚ) (cycleClass cx))
    let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 4).inv).hom η
    let jη := (complexCoefficients S.analyticPoint 4).1.1 ηU
    (jη ∈ hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 2 2) ∧
      (ηU ∈ HodgeStructure.Pure.hodgeClasses 2
        ((pureHodgeStructureDegree S 2))) := by
  letI : SmoothOfRelativeDimension 2 S.over.hom := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
    rwa [hd] at h
  intro hN
  letI : IsLocallyNoetherian S.over.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
  intro hft
  letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
  letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
  intro η ηU jη
  let HCObj : ℕ → ModuleCat ℂ := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
        (Opposite.op (TopCat.of S.analyticPoint))
  let HC : ℕ → Type := fun n => HCObj n
  letI : ∀ n, AddCommGroup (HC n) := fun n => (HCObj n).isAddCommGroup
  letI : ∀ n, Module ℂ (HC n) := fun n => (HCObj n).isModule
  letI : ∀ n, Module ℚ (HC n) := fun n =>
    Module.compHom (HC n) (algebraMap ℚ ℂ)
  letI : AddCommGroup
      ((TopCat.of S.analyticPoint).singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 4) := (HCObj 4).isAddCommGroup
  letI : Module ℂ
      ((TopCat.of S.analyticPoint).singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 4) := (HCObj 4).isModule
  letI : Module ℚ
      ((TopCat.of S.analyticPoint).singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) 4) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  let H := (pureHodgeStructureDegree S 2)
  let j := (complexCoefficients S.analyticPoint 4).1.1
  have hdim : TopologicalSpace.dim S.over.left = 2 := by
    simpa using hd
  have hpieceTop : AlgebraicGeometry.ComplexPoint.hodgePiece S.over 2 2 4 = ⊤ := by
    apply HodgeAtoms.hodgePiece_eq_top_of_forall_ne S.over 2 2 2 4
    · norm_num
    · intro p q hpq hne
      rcases hne with hp | hq
      · by_cases hp2 : p < 2
        · have hq' : 2 < q := by omega
          apply HodgeAtoms.hodgeTypeRange
          right
          rw [hdim]
          exact_mod_cast hq'
        · have hp' : 2 < p := by omega
          apply HodgeAtoms.hodgeTypeRange
          left
          rw [hdim]
          exact_mod_cast hp'
      · by_cases hq2 : q < 2
        · have hp' : 2 < p := by omega
          apply HodgeAtoms.hodgeTypeRange
          left
          rw [hdim]
          exact_mod_cast hp'
        · have hq' : 2 < q := by omega
          apply HodgeAtoms.hodgeTypeRange
          right
          rw [hdim]
          exact_mod_cast hq'
  have htop :
      HodgeAtoms.hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 2 2 = ⊤ :=
    HodgeAtoms.hodgeComponentULift_eq_top_of_hodgePiece_eq_top S 2 2 2 hpieceTop
  let EDim := Fin (TopologicalSpace.dim S.scheme) → ℂ
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.over.hom := inferInstance
  letI : IsManifold 𝓘(ℂ, EDim) ∞ S.analyticPoint := inferInstance
  letI : IsManifold 𝓘(ℝ, EDim) ∞ S.analyticPoint :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, EDim) ∞ S.analyticPoint)
  have htopDim :
      HodgeAtoms.hodgeComponentULift (E := EDim) S.analyticPoint 2 2 = ⊤ :=
    HodgeAtoms.hodgeComponentULift_eq_top_of_hodgePiece_eq_top S
      (TopologicalSpace.dim S.scheme) 2 2 hpieceTop
  let HodgeComponent : Submodule ℂ (HC 4) :=
    HodgeAtoms.hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 2 2
  have hcomponentTop : HodgeComponent = ⊤ := by
    change HodgeAtoms.hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 2 2 = ⊤
    exact htop
  have htype : jη ∈ HodgeComponent := by
    rw [hcomponentTop]
    exact Submodule.mem_top
  have hpiece : H.piece 2 2 =
      HodgeComponent.comap (j.liftBaseChange ℂ) := by
    have hspec : H.piece 2 2 =
        (HodgeAtoms.hodgeComponentULift (E := EDim) S.analyticPoint 2 2).comap
          (j.liftBaseChange ℂ) := by
      simpa [H, j] using (pureHodgeStructureDegree_piece S 2)
    calc
      H.piece 2 2 =
          (HodgeAtoms.hodgeComponentULift (E := EDim) S.analyticPoint 2 2).comap
            (j.liftBaseChange ℂ) := hspec
      _ = HodgeComponent.comap (j.liftBaseChange ℂ) := by
        rw [htopDim, hcomponentTop]
        rfl
  have hhodge : HodgeStructure.Pure.hodgeClasses 2 H =
      (HodgeComponent.restrictScalars ℚ).comap j := by
    apply HodgeAtoms.pureHodgeClass_eq_inverseImage
    simpa only [HodgeComponent] using hpiece
  refine ⟨htype, ?_⟩
  rw [hhodge]
  simpa [Submodule.mem_comap] using htype
end HodgeAtoms
