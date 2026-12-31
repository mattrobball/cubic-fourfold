module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.pairing_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.polarized_degree_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Hironaka.AnalyticSpace.KSpace
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Sets.Opens
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- The cup square of the hyperplane class pairs with the fundamental class
as the positive polarized degree, and the class is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.cup_degree"]
theorem ampleCupDegree
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2)
    (N : ℕ)
    (i : S.over ⟶ (standardProjectiveO1 N).1) (hI : IsClosedImmersion i.left)
    (deg : ℤ) (hdegpos : 0 < deg) :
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
    IsPolarizedDegree ℂ S.scheme
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 N).2) 2 deg →
    let η := hyperplaneClass S.over i
    let ηU := ((actualComplexPointSingularCohomologyULiftIso S.over ℚ 2).inv).hom η
    let jη := (complexCoefficients S.analyticPoint 2).1.1 ηU
    let cZ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint S.over)) 4 :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 2 S.over))
    let μ : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint S.over)) 4 :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint S.over)) 4 cZ
    (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
      ((TopCat.of (ComplexPoint S.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)
        ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)) μ =
      (deg : ℂ)) ∧ (jη ≠ 0) := by
  refine fun hdeg => ?_
  intro η ηU jη cZ μ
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
  have h1 := cupDegreeIntersectionCupPairing S hd
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
      (standardProjectiveO1 N).2) (hyperplaneClass S.over i)
    (hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass S.over i)
  have h2 := cupDegreePolarizedDegreeIntersection ℂ S.scheme
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
      (standardProjectiveO1 N).2) deg hdeg hd.le
  have hA : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
      ((TopCat.of (ComplexPoint S.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)
        ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)) μ =
    (deg : ℂ) := by
    rw [← h1, h2]
  refine And.intro hA ?_
  · intro h0
    have hne : (deg : ℂ) ≠ 0 := by
      exact_mod_cast hdegpos.ne'
    have hpairne : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint S.over)) 4
        ((TopCat.of (ComplexPoint S.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)
          ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη)) μ ≠ 0 := by
      rw [hA]
      exact hne
    have hαne := cupDegreePairingZero (TopCat.of (ComplexPoint S.over))
      ((actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom jη) μ hpairne
    exact hαne (by rw [h0]; exact map_zero (f := ConcreteCategory.hom
      (actualComplexPointSingularCohomologyULiftIso S.over ℂ 2).hom))
end HodgeAtoms
