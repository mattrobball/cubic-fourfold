module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_hodge_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Hironaka.AnalyticSpace.KSpace
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Separation.Sigma
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- For a smooth connected projective surface `S` over `C`, the ample class
(the rational first Chern class of the pulled-back hyperplane line bundle under
a projective embedding) lies in `H^{1,1}(S)`, its cup square pairs with the
complex-oriented fundamental class `[S]` as a strictly positive integer (the
polarized degree), and it is a nonzero element of `A_S^2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class"]
theorem ampleClass_mem_hodgeClasses
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2) :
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
    ∃ (N : ℕ), 2 ≤ N ∧
      ∃ (i : S.over ⟶ (standardProjectiveO1 N).1) (hI : IsClosedImmersion i.left),
      ∃ (deg : ℤ), 0 < deg ∧
        IsPolarizedDegree ℂ S.scheme
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
            (standardProjectiveO1 N).2) 2 deg ∧
      letI := hI
      let η := hyperplaneClass S.over i
      let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 2).inv).hom η
      let jη := (complexCoefficients S.analyticPoint 2).1.1 ηU
      let cZ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint S.over)) 4 :=
        Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 2 S.over))
      let μ : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint S.over)) 4 :=
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint S.over)) 4 cZ
      (jη ∈ hodgeComponentULift (E := Fin 2 → ℂ) S.analyticPoint 1 1) ∧
      (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
        ((TopCat.of (ComplexPoint S.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)) μ =
        (deg : ℂ)) ∧
      (ηU ∈ HodgeStructure.Pure.hodgeClasses 1
        ((pureHodgeStructureDegree S 1))) ∧
      (jη ≠ 0) := by
  obtain ⟨N, hN2, i, hI, deg, hdegpos, hdeg⟩ := ampleEmbeddingDegree S hd
  obtain ⟨hHodge11, hHodgeRat⟩ := ampleHodgeType S hd N i hI
  obtain ⟨hCup, hNe0⟩ := ampleCupDegree S hd N i hI deg hdegpos hdeg
  refine ⟨N, hN2, i, hI, deg, hdegpos, hdeg, ?_⟩
  exact ⟨hHodge11, hCup, hHodgeRat, hNe0⟩
end HodgeAtoms
