module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_with_source

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_legacy
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_at_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import Mathlib.RingTheory.LaurentSeries

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry Polynomial
open scoped DirectSum Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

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
/-- The fixed blowup comparison supplies both characteristic polynomial factorizations and
the initial resultant for the same coefficient maps. Both sets of lifts are identified with
the corresponding intrinsic polynomials over their full Novikov coefficient rings. -/
@[blueprint "blowup_euler_comparison_and_resultants"]
theorem blowupEulerComparisonAndResultants
    (Y Z : SmoothProjectiveComplexVariety)
    [ConnectedSpace Y.scheme] [ConnectedSpace Z.scheme]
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

    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (eQ : ∀ w, Fin (L w + 1) → ℕ)
    (hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a)
    (hunitQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (Varieties[Y,Z,I,r,hr,hcodim] w).over))))
    (H : ∀ w, Finset (Fin (L w + 1)))
    (hH : ∀ w, IsHodgeAdaptedBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w) (H w))
    (idx : ∀ w, Fin (s w + 1) ≃ H w)
    (hidx0 : ∀ w, (idx w 0).1 = 0)
    (hidxdeg : ∀ w i, eQ w (idx w i).1 = deg w i)
    (hidxφ : ∀ w i,
      (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 (idx w i).1 =
        complexPointULiftToBetti (Varieties[Y,Z,I,r,hr,hcodim] w).over (φ w i).val) {P : Prop}
    (consume :
      let W := Varieties[Y,Z,I,r,hr,hcodim]
      let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
      let B := NovikovLaurent[Y,A 1]
      letI : CommRing B := TauCeti.NovikovSeries.instCommRing
      let S := MvPowerSeries (Fin (s 0 + 1)) B
      letI : CommRing S := MvPowerSeries.instCommRing
      ∀ (ψt : (rings 0).finiteHomogeneous →+* S)
        (ψy : (rings 1).finiteHomogeneous →+* S)
        (ψz : Fin (r - 1) → (rings 2).finiteHomogeneous →+* S),
        BlowupEulerComparisonAtMapsCore Y Z I r hr hcodim A hA L φQ
          s m hms φ deg hφ hunit hdeg2 hdeg P ψt ψy ψz) : P := by
  exact blowupEulerComparisonWithSource Y Z I r hr hcodim A hA L φQ s m hms φ deg hφ hunit
    hdeg2 hdeg eZ n hn hnZ hrn eQ hQ hunitQ H hH idx hidx0 hidxdeg hidxφ
    (blowupEulerComparisonConsumer_ofLegacy Y Z I r hr hcodim A hA L φQ
      s m hms φ deg hφ hunit hdeg2 hdeg consume)

end HodgeAtoms
