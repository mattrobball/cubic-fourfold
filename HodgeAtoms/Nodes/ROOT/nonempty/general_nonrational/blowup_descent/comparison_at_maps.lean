module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing


public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry Polynomial
open scoped DirectSum Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group


set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)

local notation "Blowup[" X "," I "," r "," hr "," hc "]" => smoothCenterBlowupVariety X I r hr hc

-- The family consists of the blowup, the base, and the center, in that order.
local notation "Varieties[" X "," Z "," I "," r "," hr "," hc "]" =>
  (fun w : Fin 3 => if w = 0 then Blowup[X,I,r,hr,hc] else if w = 1 then X else Z)

local notation "BettiQ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint (W).over)) n)

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

local notation "NovikovLaurent[" X "," L "]" =>
  TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[X]
    (energyOnEffectiveNumericalClasses (X).structureMap L)

local notation "Novikov[" X "," L "," s "," m "]" =>
  TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    Effective[X] (energyOnEffectiveNumericalClasses (X).structureMap L)

local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))

local notation "Hℂ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W).over)) n)

attribute [local irreducible] scalarFirstEulerOperator transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti quantumPoincareBasis
attribute [local irreducible] energyOnEffectiveNumericalClasses

set_option cleanup.letToHave false in
/-- The comparison continuation for three fixed coefficient maps, without injectivity of the
source map. -/
noncomputable abbrev BlowupEulerComparisonAtMapsCore
    (Y Z : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

    (A : ∀ w, InvertibleSheaf (Varieties[Y,Z,I,r,hr,hcodim] w).scheme)
    (hA : ∀ w, IsAmple (Varieties[Y,Z,I,r,hr,hcodim] w).scheme (A w))
    (L : Fin 3 → ℕ) (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[Varieties[Y,Z,I,r,hr,hcodim] w])
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hφ : ∀ w j, ∃ (p : ℕ)
        (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (Varieties[Y,Z,I,r,hr,hcodim] w) p)),
        deg w j = 2 * p ∧
          (φ w j).val = DirectSum.of _ (2 * p)
            ((complexCoefficients (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint (2 * p)).1.1 u))
    (hunit : ∀ w, (φ w 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint))))
    (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (P : Prop) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let B := NovikovLaurent[Y,A 1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    ∀ (ψt : (rings 0).finiteHomogeneous →+* S)
      (ψy : (rings 1).finiteHomogeneous →+* S)
      (ψz : Fin (r - 1) → (rings 2).finiteHomogeneous →+* S),
      Prop :=
    fun ψt ψy ψz =>
      let W := Varieties[Y,Z,I,r,hr,hcodim]
      let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
      let B := NovikovLaurent[Y,A 1]
      letI : CommRing B := TauCeti.NovikovSeries.instCommRing
      let S := MvPowerSeries (Fin (s 0 + 1)) B
      letI : CommRing S := MvPowerSeries.instCommRing
      let e (w : Fin 3) := (quantumPoincareBasis (W w) (φQ w)).1
      let κ (w : Fin 3) := scalarFirstEulerOperator (W w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w) (e w)
      let hκ (w : Fin 3) := scalarFirstEulerOperator_invariant (W w) (A w) (hA w) (s w) (m w) (hms w)
        (φ w) (deg w) (hφ w) (hunit w) (hdeg2 w) (hdeg w) (L w) (e w)
      let f (w : Fin 3) :=
        letI : FiniteDimensional ℂ Hℂ[W w] := Module.Finite.of_basis (e w)
        baseChangeCharpoly (K := ℂ) (R := Novikov[W w,A w,s w,m w])
          (transportedHodgeSpaces (W w)).1 (κ w) (hκ w).1
      let g (w : Fin 3) :=
        letI : FiniteDimensional ℂ Hℂ[W w] := Module.Finite.of_basis (e w)
        baseChangeCharpoly (K := ℂ) (R := Novikov[W w,A w,s w,m w])
          (transportedHodgeSpaces (W w)).2 (κ w) (hκ w).2
      Function.Injective ψy →
      ∀ (F G : ∀ w : Fin 3, (rings w).finiteHomogeneous[X]),
        (∀ w, (F w).map (rings w).finiteHomogeneous.subtype = f w) →
        (∀ w, (G w).map (rings w).finiteHomogeneous.subtype = g w) →
        (∀ w, (F w).Monic) → (∀ w, (G w).Monic) →
        (F 0).map ψt = (F 1).map ψy * (∏ j, (F 2).map (ψz j)) →
        (G 0).map ψt = (G 1).map ψy * (∏ j, (G 2).map (ψz j)) →
        ∀ (gInit : (rings 1).finiteHomogeneous[X]) (fInit : (rings 2).finiteHomogeneous[X]),
          gInit.map (rings 1).finiteHomogeneous.subtype = g 1 →
          fInit.map (rings 2).finiteHomogeneous.subtype = f 2 →
          (∀ j, Polynomial.resultant (R := S) (gInit.map ψy) (fInit.map (ψz j)) ≠ 0) →
          P

set_option cleanup.letToHave false in
/-- The comparison continuation specialized to three fixed coefficient maps. -/
@[blueprint "blowup_euler_comparison_at_maps"]
noncomputable abbrev BlowupEulerComparisonAtMaps
    (Y Z : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

    (A : ∀ w, InvertibleSheaf (Varieties[Y,Z,I,r,hr,hcodim] w).scheme)
    (hA : ∀ w, IsAmple (Varieties[Y,Z,I,r,hr,hcodim] w).scheme (A w))
    (L : Fin 3 → ℕ) (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[Varieties[Y,Z,I,r,hr,hcodim] w])
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hφ : ∀ w j, ∃ (p : ℕ)
        (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (Varieties[Y,Z,I,r,hr,hcodim] w) p)),
        deg w j = 2 * p ∧
          (φ w j).val = DirectSum.of _ (2 * p)
            ((complexCoefficients (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint (2 * p)).1.1 u))
    (hunit : ∀ w, (φ w 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint))))
    (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (P : Prop) :
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let B := NovikovLaurent[Y,A 1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    ∀ (ψt : (rings 0).finiteHomogeneous →+* S)
      (ψy : (rings 1).finiteHomogeneous →+* S)
      (ψz : Fin (r - 1) → (rings 2).finiteHomogeneous →+* S),
      Prop :=
    fun ψt ψy ψz =>
      Function.Injective ψt →
        BlowupEulerComparisonAtMapsCore Y Z I r hr hcodim A hA L φQ s m hms φ deg hφ hunit
          hdeg2 hdeg P ψt ψy ψz

end HodgeAtoms
