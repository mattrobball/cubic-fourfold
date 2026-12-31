module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.primary_correlator_target_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.represented_classes_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence)

/-- Numerical genus-zero primary Gromov–Witten correlators, as defined in
`numericalPrimaryCorrelator` from the Behrend–Fantechi virtual classes, are invariant under a
compatible isomorphism `e : Y ≅ Y'` of smooth connected projective complex varieties, pairing
analytic cohomology pullback with the effective numerical curve-class pushforward `eCurve`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.correlator_invariance"]
theorem numericalPrimaryCorrelator_iso_invariance
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (eCurve : effectiveNumericalCurveClasses Y.structureMap ≃+
      effectiveNumericalCurveClasses Y'.structureMap)
    (heCurve :
      letI : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.structureMap
      letI : CompactSpace Y'.scheme := QuasiCompact.compactSpace_of_compactSpace Y'.structureMap
      ∀ (x : Y.scheme) (hx : Order.height x = 1),
        ∃ (hx' : Order.height (e.hom.base x) = 1),
          ∀ (hmem : QuotientAddGroup.mk'
            (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
              (oneCyclePairing Y.structureMap L).ker)
            ((curveEquivalence Y.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
            effectiveNumericalCurveClasses Y.structureMap),
          (eCurve ⟨_, hmem⟩).1 =
            QuotientAddGroup.mk'
              (⨅ L' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme,
                (oneCyclePairing Y'.structureMap L').ker)
              ((curveEquivalence Y'.scheme).symm (Finsupp.single ⟨e.hom.base x, hx'⟩ 1)))
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y'.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eTau : (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y'.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
      (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
      DirectSum.lmap (fun r => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop r).hom)
    numericalPrimaryCorrelator Y n d (fun i => eTau (α i)) =
      numericalPrimaryCorrelator Y' n (eCurve d) α := by
  classical
  intro eTop eTau
  have hbij : Function.Bijective (IntegralKronecker.integralHomologyMap 2 eTop) := by
    haveI : IsIso (Over.homMk e.hom he : Y.over ⟶ Y'.over) := by
      haveI : IsIso ((Over.forget _).map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) :=
        inferInstanceAs (IsIso e.hom)
      exact isIso_of_reflects_iso _ (Over.forget _)
    haveI : IsIso eTop := by
      change IsIso (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over))
      exact Functor.map_isIso complexAnalytification (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    rw [IntegralKronecker.integralHomologyMap_def]
    exact ConcreteCategory.bijective_of_isIso _
  let E := IntegralKronecker.integralHomologyMap 2 eTop
  have hE : Function.Bijective E := hbij
  let s : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :=
    (representedStableMapHomologyClasses_finite Y d).toFinset
  have hs : ∀ β, β ∈ s ↔ β ∈ representedStableMapHomologyClasses Y.over d :=
    fun β => Set.Finite.mem_toFinset _
  have hrep : ∀ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over),
      E β ∈ representedStableMapHomologyClasses Y'.over (eCurve d) ↔
        β ∈ representedStableMapHomologyClasses Y.over d := by
    intro β
    exact representedClasses_targetIso Y Y' e he eCurve heCurve d β
  have hs' : ∀ β, β ∈ s.image E ↔ β ∈ representedStableMapHomologyClasses Y'.over (eCurve d) := by
    intro β
    obtain ⟨b, rfl⟩ := hE.2 β
    exact (hE.1.mem_finset_image).trans ((hs b).trans (hrep b).symm)
  refine (numericalPrimaryCorrelator_eq_sum Y n d s hs _).trans
    (Eq.trans ?_ (numericalPrimaryCorrelator_eq_sum Y' n (eCurve d) (s.image E) hs' α).symm)
  rw [Finset.sum_image (fun a _ b _ h => hE.1 h)]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Eq.trans ?_ (primaryCorrelator_targetIso Y Y' e he n β α)
  refine congrArg (primaryCorrelator Y n β) (funext fun i => ?_)
  exact (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℂ eTop) (α i)).symm

end HodgeAtoms
