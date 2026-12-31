module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class.hodge_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class.pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- The point class of a closed point on a smooth connected projective surface lies in
`H^{2,2}` and is a nonzero element of `A_S^4`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class"]
theorem pointClass_mem_hodgeClasses
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (x : S.scheme) (hx : IsClosed ({x} : Set S.scheme)) :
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
    ∃ cx : ↥(cyclesOfDimension S.scheme 0),
      (cx : AlgebraicCycle S.scheme ℤ) = Function.locallyFinsuppWithin.single x 1 ∧
      let η := projectiveCohomologicalClass S.over 2 0
        (TensorProduct.tmul ℤ (1 : ℚ) (cycleClass cx))
      let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 4).inv).hom η
      let jη := (complexCoefficients S.analyticPoint 4).1.1 ηU
      (jη ∈ hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 2 2) ∧
      (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 4).hom jη)
          (rationalFundamentalClass 2 S.over) = 1) ∧
      (ηU ∈ HodgeStructure.Pure.hodgeClasses 2
        ((pureHodgeStructureDegree S 2))) ∧
      (jη ≠ 0) := by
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
  have hxdim : x ∈ pointsOfDimension S.scheme 0 := by
    rw [mem_pointsOfDimension]
    exact ⟨0, Scheme.height_of_isClosed hx, by simp⟩
  refine ⟨⟨Function.locallyFinsuppWithin.single x 1,
    Chow.single_mem_cyclesOfDimension hxdim⟩, rfl, ?_⟩
  intro η ηU jη
  have hType := pointClass_hodgeType S hd x hx
    ⟨Function.locallyFinsuppWithin.single x 1,
      Chow.single_mem_cyclesOfDimension hxdim⟩ rfl
  set_option backward.isDefEq.respectTransparency false in
  obtain ⟨h1, h2⟩ := hType
  with_reducible refine ⟨h1, ?_⟩
  have hPair := pointClass_pairing S hd x hx
    ⟨Function.locallyFinsuppWithin.single x 1,
      Chow.single_mem_cyclesOfDimension hxdim⟩ rfl
  with_reducible refine ⟨?_, h2, ?_⟩
  · with_reducible exact hPair
  · intro hzero
    have hPairParent :
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
        ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 4).hom jη)
        (rationalFundamentalClass 2 S.over) = 1 :=
      hPair
    rw [hzero, map_zero, map_zero] at hPairParent
    exact zero_ne_one hPairParent
end HodgeAtoms
