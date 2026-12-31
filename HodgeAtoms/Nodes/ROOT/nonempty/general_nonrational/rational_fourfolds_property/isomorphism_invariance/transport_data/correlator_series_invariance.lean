module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.correlator_invariance
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import Mathlib.RingTheory.Coalgebra.IsFrobenius

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence)

/-- Under a compatible isomorphism `e : Y ≅ Y'` of smooth connected projective complex varieties,
the induced Novikov ring isomorphism `Φ` carries the restricted correlator series of `Y`
evaluated on pulled-back classes to that of `Y'`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.correlator_series_invariance"]
theorem restrictedCorrelatorSeries_iso_invariance
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (A' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme)
    (hA' : IsAmple Y'.scheme A')
    (hA : IsAmple Y.scheme ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A'))
    (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (φ' : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y').1.1)
    (hφ_val : ∀ j, (φ j).val =
      DirectSum.lmap (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ))
          (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) n).hom) (φ' j).val)
    (eCurve : ↥(effectiveNumericalCurveClasses Y.structureMap) ≃+
      ↥(effectiveNumericalCurveClasses Y'.structureMap))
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
    (Φ : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')) ≃+*
      TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y'.structureMap))
        (energyOnEffectiveNumericalClasses Y'.structureMap A'))
    (hΦ_coeff : ∀ f β, (Φ f).coeff (eCurve β) = f.coeff β)
    (a b c : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eBetti := DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
    Φ (restrictedCorrelatorSeries Y ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj A')
        hA s m φ (eBetti a) (eBetti b) (eBetti c)) =
      restrictedCorrelatorSeries Y' A' hA' s m φ' a b c := by
  intro eTop eBetti
  let eTau := DirectSum.lmap (fun r => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop r).hom)
  obtain ⟨_, _, hULiftToBetti, hBettiToTauOrd, _, _, _, _, _⟩ := hodgeTransport_of_iso Y Y' e he
  have hBettiToTau : ∀ x,
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti x) =
        eTau (complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) x) := by
    intro x
    have h := hBettiToTauOrd x
    rw [ordinaryCohomologyPullback_toLinearMap ℂ eTop] at h
    simp only [eTau, DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap] at h ⊢
    exact h
  have hBulk : ∀ j : Fin (s + 1),
      restrictedBulkInsertion Y s φ j = eBetti (restrictedBulkInsertion Y' s φ' j) := by
    intro j
    unfold restrictedBulkInsertion
    rw [hφ_val j]
    exact hULiftToBetti (φ' j).val
  apply TauCeti.NovikovSeries.ext
  intro d'
  obtain ⟨d, rfl⟩ := eCurve.surjective d'
  rw [hΦ_coeff]
  apply MvPowerSeries.ext
  intro ex
  unfold restrictedCorrelatorSeries
  dsimp only [MvPowerSeries.coeff_apply]
  unfold restrictedProductCoefficient
  dsimp only
  refine congrArg (fun z : ℂ => z / _) ?_
  let vars : List {i : Fin (s + 1) // m < i.val} :=
    (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
  let unitY : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
    DirectSum.of _ 0 ((TopCat.of (ComplexPoint Y.over)).singularCohomologyZeroOne (k := ℂ))
  let unitY' : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y'.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
    DirectSum.of _ 0 ((TopCat.of (ComplexPoint Y'.over)).singularCohomologyZeroOne (k := ℂ))
  have heTau_unit : eTau unitY' = unitY :=
    (DirectSum.lmap_of (fun r => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop r).hom) 0 _).trans
      (congrArg _ (TauCeti.singularCohomologyMap_singularCohomologyZeroOne eTop))
  let blocksY := List.replicate (ex none) unitY ++
    vars.flatMap (fun i => List.replicate (ex (some i))
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (restrictedBulkInsertion Y s φ i.val)))
  let blocksY' := List.replicate (ex none) unitY' ++
    vars.flatMap (fun i => List.replicate (ex (some i))
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) (restrictedBulkInsertion Y' s φ' i.val)))
  have hblocks : blocksY = blocksY'.map eTau := by
    dsimp only [blocksY, blocksY']
    rw [List.map_append, List.map_replicate, heTau_unit, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [List.map_replicate, hBulk i.val, hBettiToTau]
  have hlen : blocksY.length = blocksY'.length := by
    rw [hblocks, List.length_map]
  have hcorr := numericalPrimaryCorrelator_iso_invariance Y Y' e he eCurve heCurve
    (3 + blocksY'.length) d
    (Fin.append ![complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) a,
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) b,
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) c] blocksY'.get)
  have harg : (fun i : Fin (3 + blocksY'.length) =>
      eTau (Fin.append ![complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) a,
        complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) b,
        complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) c] blocksY'.get i)) =
      Fin.append ![complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti a),
        complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti b),
        complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti c)]
        (fun j : Fin blocksY'.length => blocksY.get (j.cast hlen.symm)) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      fin_cases j
      · exact (hBettiToTau a).symm
      · exact (hBettiToTau b).symm
      · exact (hBettiToTau c).symm
    · intro j
      simp only [Fin.append_right, List.get_eq_getElem]
      simp only [hblocks, List.getElem_map, Fin.val_cast]
  have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (v₁ : Fin (3 + m₁) → _) (v₂ : Fin (3 + m₂) → _),
      (∀ i : Fin (3 + m₂), v₁ (i.cast (congrArg (3 + ·) hm.symm)) = v₂ i) →
      numericalPrimaryCorrelator Y (3 + m₁) d v₁ = numericalPrimaryCorrelator Y (3 + m₂) d v₂ := by
    intro m₁ m₂ hm v₁ v₂ hv
    subst hm
    congr 1
    exact funext hv
  rw [hcast blocksY.length blocksY'.length hlen _
    (Fin.append ![complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti a),
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti b),
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti c)]
      (fun j : Fin blocksY'.length => blocksY.get (j.cast hlen.symm)))
    (fun i => by
      refine Fin.addCases ?_ ?_ i
      · intro j
        have h1 : (Fin.castAdd blocksY'.length j).cast (congrArg (3 + ·) hlen.symm) =
            Fin.castAdd blocksY.length j := Fin.ext rfl
        rw [h1, Fin.append_left, Fin.append_left]
      · intro j
        have h2 : (Fin.natAdd 3 j).cast (congrArg (3 + ·) hlen.symm) =
            Fin.natAdd 3 (j.cast hlen.symm) := Fin.ext rfl
        rw [h2, Fin.append_right, Fin.append_right])]
  rw [← harg]
  exact hcorr

end HodgeAtoms
