module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.base_factor_multiplicity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.ambient_basis_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_and_resultants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.product_pair_multiplicity.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_blowup_presentation_from_pointwise_codimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.numerical_classes_torsion_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.data_exists

import TauCeti.RingTheory.NovikovSeries.LeadingTerm
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import Hironaka.Scheme.BlowUp.Defs
public import Mathlib.RingTheory.LaurentSeries

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry Polynomial
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)

local notation "Blowup[" X "," I "," r "," hr "," hc "]" => smoothCenterBlowupVariety X I r hr hc

-- The family consists of the blowup, the base, and the center, in that order.
local notation "Varieties[" X "," Z "," I "," r "," hr "," hc "]" =>
  (fun w : Fin 3 => if w = 0 then Blowup[X,I,r,hr,hc] else if w = 1 then X else Z)

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

local notation "NovikovLaurent[" X "," L "]" =>
  TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[X]
    (energyOnEffectiveNumericalClasses (X).structureMap L)

local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))


local notation "BettiQ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint (W).over)) n)

local notation "Hℂ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W).over)) n)

/-- Coefficient lifts and a pair of monic products witnessing multiplicity descent. -/
private def BaseFactorMultiplicityData {C : Type} [CommRing C] (f g : C[X]) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (ι : R →+* C) (_ : Function.Injective ι)
    (f' g' : R[X]) (_ : f'.map ι = f) (_ : g'.map ι = g)
    (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra ℚ S)
    (ψ : R →+* S) (_ : Function.Injective ψ)
    (n : ℕ) (h : Fin n → S[X]) (_ : ∀ j, (h j).Monic) (k : S[X]) (_ : k.Monic)
    (_ : ∀ j, Polynomial.resultant (R := S) (g'.map ψ) (h j) ≠ 0)
    (hF : (f'.map ψ * ∏ j, h j).Monic) (hG : (g'.map ψ * k).Monic),
    StarCondition (f'.map ψ * ∏ j, h j) (g'.map ψ * k) hF hG

/-- Package the monic products over the comparison domain for descent to the base. -/
private theorem eulerDescentData_of_products
    {C R S : Type} [CommRing C] [CommRing R] [CommRing S] [IsDomain S] [Algebra ℚ S]
    (ι : R →+* C) (hι : Function.Injective ι)
    (ψ : R →+* S) (hψ : Function.Injective ψ)
    {f g : C[X]} (f' g' : R[X]) (hf : f'.map ι = f) (hg : g'.map ι = g)
    (hf' : f'.Monic) (hg' : g'.Monic)
    {n : ℕ} (centerF centerG : Fin n → S[X])
    (hCenterF : ∀ j, (centerF j).Monic) (hCenterG : ∀ j, (centerG j).Monic)
    (hRes : ∀ j, Polynomial.resultant (R := S) (g'.map ψ) (centerF j) ≠ 0)
    (hStar : ∀ (hF : (f'.map ψ * ∏ j, centerF j).Monic)
        (hG : (g'.map ψ * ∏ j, centerG j).Monic),
      StarCondition (f'.map ψ * ∏ j, centerF j) (g'.map ψ * ∏ j, centerG j) hF hG) :
    BaseFactorMultiplicityData f g := by
  unfold BaseFactorMultiplicityData
  have hProdF := Polynomial.monic_prod_of_monic Finset.univ centerF (fun j _ => hCenterF j)
  have hProdG := Polynomial.monic_prod_of_monic Finset.univ centerG (fun j _ => hCenterG j)
  have hF := (hf'.map ψ).mul hProdF
  have hG := (hg'.map ψ).mul hProdG
  exact ⟨R, inferInstance, ι, hι, f', g', hf, hg, S, inferInstance, inferInstance,
    inferInstance, ψ, hψ, n, centerF, hCenterF, ∏ j, centerG j, hProdG, hRes, hF, hG, hStar hF hG⟩

local notation "Novikov[" X "," L "," s "," m "]" =>
  TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    Effective[X] (energyOnEffectiveNumericalClasses (X).structureMap L)

attribute [local irreducible] energyOnEffectiveNumericalClasses
attribute [local irreducible] hodgeClassSpaces transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] scalarFirstEulerOperator complexPointULiftToBetti quantumPoincareBasis
attribute [local irreducible] smoothCenterBlowupVariety Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup

/-- The actual base ample energy gives a domain over the effective numerical curve monoid. -/
private theorem novikovLaurentComparison_isDomain
    (Y : SmoothProjectiveComplexVariety) (A : InvertibleSheaf Y.scheme) (s : ℕ) :
    IsDomain (MvPowerSeries (Fin (s + 1)) NovikovLaurent[Y,A]) := by
  have : IsAddTorsionFree (oneCycleGroup Y.scheme ⧸
      (⨅ D : InvertibleSheaf Y.scheme, (oneCyclePairing Y.structureMap D).ker)) :=
    numericalCurveClasses_torsionFree Y
  have : IsDomain (AddMonoidAlgebra (LaurentSeries ℂ) Effective[Y]) :=
    torsionFreeAddMonoidAlgebraIsDomain (effectiveNumericalCurveClasses Y.structureMap) _
  have : IsDomain NovikovLaurent[Y,A] := TauCeti.NovikovSeries.instIsDomain
  exact NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (s + 1)) NovikovLaurent[Y,A])

/-- Two lifts of the same polynomial along an injective ring map agree, so a resultant condition may
be moved from one pair of lifts to another. -/
private theorem resultant_ne_zero_of_lifts {R₁ R₂ C₁ C₂ S : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing C₁] [CommRing C₂] [CommRing S]
    {ι₁ : R₁ →+* C₁} (h₁ : Function.Injective ι₁) {ι₂ : R₂ →+* C₂} (h₂ : Function.Injective ι₂)
    {p p' : R₁[X]} {q q' : R₂[X]} {a : C₁[X]} {b : C₂[X]}
    (hp : p.map ι₁ = a) (hp' : p'.map ι₁ = a) (hq : q.map ι₂ = b) (hq' : q'.map ι₂ = b)
    (ψ₁ : R₁ →+* S) (ψ₂ : R₂ →+* S)
    (h : Polynomial.resultant (R := S) (p'.map ψ₁) (q'.map ψ₂) ≠ 0) :
    Polynomial.resultant (R := S) (p.map ψ₁) (q.map ψ₂) ≠ 0 := by
  obtain rfl := Polynomial.map_injective ι₁ h₁ (hp.trans hp'.symm)
  obtain rfl := Polynomial.map_injective ι₂ h₂ (hq.trans hq'.symm)
  exact h

/-- A consumer of the polynomial comparison, over arbitrary rings: polynomials with lifts to the
source, base and center rings, whose images factor over a domain and whose initial resultants are
nonzero, satisfy what the consumer asks for. -/
private theorem serve_polynomial_consumer {k : ℕ} {Rt Ry Rz S Ct Cy Cz : Type}
    [CommRing Rt] [CommRing Ry] [CommRing Rz] [CommRing S] [CommRing Ct] [CommRing Cy] [CommRing Cz]
    (hS : IsDomain S) (qS : Algebra ℂ S)
    {ιt : Rt →+* Ct} (hιt : Function.Injective ιt) {ιy : Ry →+* Cy} (hιy : Function.Injective ιy)
    {ιz : Rz →+* Cz} (hιz : Function.Injective ιz)
    {f₀ g₀ : Ct[X]} {f₁ g₁ : Cy[X]} {f₂ : Cz[X]} {P : Prop}
    (consume : ∀ (Rb R S : Type) [CommRing Rb] [CommRing R] [CommRing S] [IsDomain S] [Algebra ℚ S]
        (ιb : Rb →+* Ct) (ι : R →+* Cy),
        Function.Injective ιb → Function.Injective ι →
        ∀ (ψb : Rb →+* S) (ψ : R →+* S), Function.Injective ψ →
        ∀ (fb gb : Rb[X]) (fy gy : R[X]),
          fb.map ιb = f₀ → gb.map ιb = g₀ → fy.map ι = f₁ → gy.map ι = g₁ →
          fy.Monic → gy.Monic →
          ∀ (centerF centerG : Fin k → S[X]),
            (∀ j, (centerF j).Monic) → (∀ j, (centerG j).Monic) →
            (∀ j, Polynomial.resultant (R := S) (gy.map ψ) (centerF j) ≠ 0) →
            fb.map ψb = fy.map ψ * (∏ j, centerF j) →
            gb.map ψb = gy.map ψ * (∏ j, centerG j) →
            P)
    {ψt : Rt →+* S} {ψy : Ry →+* S} {ψz : Fin k → Rz →+* S} (hψy : Function.Injective ψy)
    {F₀ G₀ : Rt[X]} {F₁ G₁ g' : Ry[X]} {F₂ G₂ f' : Rz[X]}
    (hF₀ : F₀.map ιt = f₀) (hG₀ : G₀.map ιt = g₀) (hF₁ : F₁.map ιy = f₁) (hG₁ : G₁.map ιy = g₁)
    (hF₂ : F₂.map ιz = f₂) (mF₁ : F₁.Monic) (mG₁ : G₁.Monic) (mF₂ : F₂.Monic) (mG₂ : G₂.Monic)
    (hF : F₀.map ψt = F₁.map ψy * ∏ j, F₂.map (ψz j))
    (hG : G₀.map ψt = G₁.map ψy * ∏ j, G₂.map (ψz j))
    (hg' : g'.map ιy = g₁) (hf' : f'.map ιz = f₂)
    (hres : ∀ j, Polynomial.resultant (R := S) (g'.map ψy) (f'.map (ψz j)) ≠ 0) : P :=
  letI : Algebra ℚ S := ((algebraMap ℂ S).comp (algebraMap ℚ ℂ)).toAlgebra
  consume Rt Ry S ιt ιy hιt hιy ψt ψy hψy F₀ G₀ F₁ G₁ hF₀ hG₀ hF₁ hG₁ mF₁ mG₁
    (fun j => F₂.map (ψz j)) (fun j => G₂.map (ψz j)) (fun j => mF₂.map (ψz j))
    (fun j => mG₂.map (ψz j))
    (fun j => resultant_ne_zero_of_lifts hιy hιz hG₁ hg' hF₂ hf' ψy (ψz j) (hres j)) hF hG

set_option cleanup.letToHave false in
/-- The quantified statement that a consumer of the polynomial comparison serves the comparison at
three fixed coefficient maps, named to elaborate its types separately from its proof. -/
private abbrev blowupEulerPolynomialCoreStatement : Prop :=
  ∀ (Y Z : SmoothProjectiveComplexVariety)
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
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k) {P : Prop}
    (consume :
      let W := Varieties[Y,Z,I,r,hr,hcodim]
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
      ∀ (Rb R S : Type) [CommRing Rb] [CommRing R] [CommRing S] [IsDomain S] [Algebra ℚ S]
        (ιb : Rb →+* Novikov[W 0,A 0,s 0,m 0]) (ι : R →+* Novikov[W 1,A 1,s 1,m 1]),
        Function.Injective ιb → Function.Injective ι →
        ∀ (ψb : Rb →+* S) (ψ : R →+* S), Function.Injective ψ →
        ∀ (fb gb : Rb[X]) (fy gy : R[X]),
          fb.map ιb = f 0 → gb.map ιb = g 0 → fy.map ι = f 1 → gy.map ι = g 1 →
          fy.Monic → gy.Monic →
          ∀ (centerF centerG : Fin (r - 1) → S[X]),
            (∀ j, (centerF j).Monic) → (∀ j, (centerG j).Monic) →
            (∀ j, Polynomial.resultant (R := S) (gy.map ψ) (centerF j) ≠ 0) →
            fb.map ψb = fy.map ψ * (∏ j, centerF j) →
            gb.map ψb = gy.map ψ * (∏ j, centerG j) →
            P),
    let W := Varieties[Y,Z,I,r,hr,hcodim]
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
    let B := NovikovLaurent[Y,A 1]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s 0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    ∀ (ψt : (rings 0).finiteHomogeneous →+* S) (ψy : (rings 1).finiteHomogeneous →+* S)
      (ψz : Fin (r - 1) → (rings 2).finiteHomogeneous →+* S),
      BlowupEulerComparisonAtMapsCore Y Z I r hr hcodim A hA L φQ s m hms φ deg hφ hunit
        hdeg2 hdeg P ψt ψy ψz

set_option cleanup.letToHave false in
/-- A consumer of characteristic polynomial lifts is served by lifts to the finite homogeneous
coefficient rings of three varieties, for any comparison ring that is a domain. -/
private theorem serve_characteristic_consumer (W : Fin 3 → SmoothProjectiveComplexVariety)
    (A : ∀ w, InvertibleSheaf (W w).scheme)
    (hA : ∀ w, IsAmple (W w).scheme (A w))
    (L : Fin 3 → ℕ) (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[W w])
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (W w)).1.1)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hφ : ∀ w j, ∃ (p : ℕ)
        (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (W w) p)),
        deg w j = 2 * p ∧
          (φ w j).val = DirectSum.of _ (2 * p)
            ((complexCoefficients (W w).analyticPoint (2 * p)).1.1 u))
    (hunit : ∀ w, (φ w 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (W w).analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (W w).analyticPoint))))
    (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    {k : ℕ} {S : Type} [CommRing S] (hS : IsDomain S) (qS : Algebra ℂ S) {P : Prop}
    (consume :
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
      ∀ (Rb R S : Type) [CommRing Rb] [CommRing R] [CommRing S] [IsDomain S] [Algebra ℚ S]
        (ιb : Rb →+* Novikov[W 0,A 0,s 0,m 0]) (ι : R →+* Novikov[W 1,A 1,s 1,m 1]),
        Function.Injective ιb → Function.Injective ι →
        ∀ (ψb : Rb →+* S) (ψ : R →+* S), Function.Injective ψ →
        ∀ (fb gb : Rb[X]) (fy gy : R[X]),
          fb.map ιb = f 0 → gb.map ιb = g 0 → fy.map ι = f 1 → gy.map ι = g 1 →
          fy.Monic → gy.Monic →
          ∀ (centerF centerG : Fin k → S[X]),
            (∀ j, (centerF j).Monic) → (∀ j, (centerG j).Monic) →
            (∀ j, Polynomial.resultant (R := S) (gy.map ψ) (centerF j) ≠ 0) →
            fb.map ψb = fy.map ψ * (∏ j, centerF j) →
            gb.map ψb = gy.map ψ * (∏ j, centerG j) →
            P) :
    let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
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
    ∀ (ψt : (rings 0).finiteHomogeneous →+* S) (ψy : (rings 1).finiteHomogeneous →+* S)
      (ψz : Fin k → (rings 2).finiteHomogeneous →+* S),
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
          P := by
  intro rings e κ hκ f g ψt ψy ψz hψy F G hF hG hMonicF hMonicG hProdF hProdG gInit fInit hgInit
    hfInit hInit
  have q1 := @serve_polynomial_consumer k (rings 0).finiteHomogeneous
    (rings 1).finiteHomogeneous (rings 2).finiteHomogeneous S
    Novikov[W 0,A 0,s 0,m 0] Novikov[W 1,A 1,s 1,m 1] Novikov[W 2,A 2,s 2,m 2]
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    hS qS
  have q2 := @q1 (rings 0).finiteHomogeneous.subtype Subtype.val_injective
  have q3 := @q2 (rings 1).finiteHomogeneous.subtype Subtype.val_injective
  have q4 := @q3 (rings 2).finiteHomogeneous.subtype Subtype.val_injective
  have q5 := @q4 _ _ _ _ (Polynomial.map (rings 2).finiteHomogeneous.subtype (F 2)) P consume
  have q6 := @q5 ψt ψy ψz hψy (F 0) (G 0) (F 1) (G 1) gInit (F 2) (G 2) fInit
  have q7 := q6 (hF 0) (hG 0) (hF 1) (hG 1) rfl
  have q8 := q7 (hMonicF 1) (hMonicG 1) (hMonicF 2) (hMonicG 2) hProdF hProdG
  exact q8 hgInit (hfInit.trans (hF 2).symm) hInit

set_option cleanup.letToHave false in
/-- A consumer of the polynomial comparison serves the comparison at three fixed coefficient maps:
the base and center lifts are matched in the initial resultant. -/
private theorem blowupEulerPolynomialComparison_core : blowupEulerPolynomialCoreStatement := by
  intro Y Z instCY instCZ I instI instS r hr hcodim A hA L φQ s m hms φ deg
    hφ hunit hdeg2 hdeg P consume W rings B S ψt ψy ψz
  have hdom := novikovLaurentComparison_isDomain Y (A 1) (s 0)
  have c1 := @serve_characteristic_consumer Varieties[Y,Z,I,r,hr,hcodim] A hA L φQ s m hms φ deg
    hφ hunit hdeg2 hdeg (r - 1) S inferInstance hdom inferInstance P
  have c2 := c1 consume
  exact c2 ψt ψy ψz

set_option cleanup.letToHave false in
/-- The quantified polynomial comparison statement, named to elaborate its types separately from its proof. -/
private abbrev blowupEulerPolynomialComparisonStatement : Prop :=
  ∀ (Y Z : SmoothProjectiveComplexVariety)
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
      ∀ (Rb R S : Type) [CommRing Rb] [CommRing R] [CommRing S] [IsDomain S] [Algebra ℚ S]
        (ιb : Rb →+* Novikov[W 0,A 0,s 0,m 0]) (ι : R →+* Novikov[W 1,A 1,s 1,m 1]),
        Function.Injective ιb → Function.Injective ι →
        ∀ (ψb : Rb →+* S) (ψ : R →+* S), Function.Injective ψ →
        ∀ (fb gb : Rb[X]) (fy gy : R[X]),
          fb.map ιb = f 0 → gb.map ιb = g 0 → fy.map ι = f 1 → gy.map ι = g 1 →
          fy.Monic → gy.Monic →
          ∀ (centerF centerG : Fin (r - 1) → S[X]),
            (∀ j, (centerF j).Monic) → (∀ j, (centerG j).Monic) →
            (∀ j, Polynomial.resultant (R := S) (gy.map ψ) (centerF j) ≠ 0) →
            fb.map ψb = fy.map ψ * (∏ j, centerF j) →
            gb.map ψb = gy.map ψ * (∏ j, centerG j) →
            P), P

/-- Extract the intrinsic characteristic-polynomial identities from the block comparison
and match the base and center lifts in the initial resultant. -/
private theorem blowupEulerPolynomialComparison : blowupEulerPolynomialComparisonStatement := by
  intro Y Z instCY instCZ I instI instS r hr hcodim A hA L φQ s m hms φ deg
    hφ hunit hdeg2 hdeg eZ n hn hnZ hrn eQ hQ hunitQ H hH idx hidx0 hidxdeg hidxφ P consume
  exact @blowupEulerComparisonAndResultants Y Z instCY instCZ I instI instS r hr hcodim
    A hA L φQ s m hms φ deg hφ hunit hdeg2 hdeg eZ n hn hnZ hrn eQ hQ hunitQ
    H hH idx hidx0 hidxdeg hidxφ P
    (@blowupEulerPolynomialComparison_core Y Z instCY instCZ I instI instS r hr hcodim
      A hA L φQ s m hms φ deg hφ hunit hdeg2 hdeg P consume)

/-- The characteristic polynomial of a restriction depends only on the operator. -/
private theorem baseChangeCharpoly_eq_of_operator_eq {K R V : Type*} [Field K] [CommRing R]
    [Algebra K R] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : Submodule K V) {κ κ' : (R ⊗[K] V) →ₗ[R] (R ⊗[K] V)}
    (hκ : ∀ x ∈ U.baseChange R, κ x ∈ U.baseChange R)
    (hκ' : ∀ x ∈ U.baseChange R, κ' x ∈ U.baseChange R) (h : κ = κ') :
    baseChangeCharpoly U κ hκ = baseChangeCharpoly U κ' hκ' := by
  subst κ'
  exact congrArg (baseChangeCharpoly U κ) (Subsingleton.elim hκ hκ')

/-- Apply blowup multiplicity to the given product identities and package the resulting
descent data, with the intrinsic blowup lifts supplied over their full coefficient ring. -/
private theorem eulerDescentData_of_blowupProducts
    (Yt : SmoothProjectiveComplexVariety) (hYt : TripleRootProperty Yt)
    (AY : TauCeti.AlgebraicGeometry.InvertibleSheaf Yt.scheme)
    (hAY : IsAmple Yt.scheme AY) (sY mY : ℕ) (hmsY : mY ≤ sY)
    (φY : Module.Basis (Fin (sY + 1)) ℂ (hodgeClassSpaces Yt).1.1)
    (degY : Fin (sY + 1) → ℕ)
    (hφY : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Yt p)),
      degY j = 2 * p ∧
        (φY j).val = DirectSum.of _ (2 * p) ((complexCoefficients Yt.analyticPoint (2 * p)).1.1 a))
    (hunitY : (φY 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Yt.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Yt.analyticPoint))))
    (hdeg2Y : ∀ i : Fin (sY + 1), 1 ≤ i.val → i.val ≤ mY → degY i = 2)
    (hdegY : ∀ i : Fin (sY + 1), mY < i.val → ∃ k : ℕ, 2 ≤ k ∧ degY i = 2 * k)
    (LY : ℕ)
    (eY : Module.Basis (Fin (LY + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Yt.over)) n))
    {C R Rb S : Type} [CommRing C] [CommRing R] [CommRing Rb] [CommRing S]
    [IsDomain S] [Algebra ℚ S]
    (ιb : Rb →+* Novikov[Yt,AY,sY,mY]) (hιb : Function.Injective ιb)
    (fb gb : Rb[X])
    (hfb : letI : FiniteDimensional ℂ Hℂ[Yt] := Module.Finite.of_basis eY
      fb.map ιb = baseChangeCharpoly (K := ℂ) (R := Novikov[Yt,AY,sY,mY]) (transportedHodgeSpaces Yt).1
        (scalarFirstEulerOperator Yt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY)
        (scalarFirstEulerOperator_invariant Yt AY hAY sY mY hmsY φY degY
          hφY hunitY hdeg2Y hdegY LY eY).1)
    (hgb : letI : FiniteDimensional ℂ Hℂ[Yt] := Module.Finite.of_basis eY
      gb.map ιb = baseChangeCharpoly (K := ℂ) (R := Novikov[Yt,AY,sY,mY]) (transportedHodgeSpaces Yt).2
        (scalarFirstEulerOperator Yt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY)
        (scalarFirstEulerOperator_invariant Yt AY hAY sY mY hmsY φY degY
          hφY hunitY hdeg2Y hdegY LY eY).2)
    (ψb : Rb →+* S)
    (ι : R →+* C) (hι : Function.Injective ι)
    (ψ : R →+* S) (hψ : Function.Injective ψ)
    {f g : C[X]} (f' g' : R[X]) (hf : f'.map ι = f) (hg : g'.map ι = g)
    (hf' : f'.Monic) (hg' : g'.Monic)
    {n : ℕ} (centerF centerG : Fin n → S[X])
    (hCenterF : ∀ j, (centerF j).Monic) (hCenterG : ∀ j, (centerG j).Monic)
    (hRes : ∀ j, Polynomial.resultant (R := S) (g'.map ψ) (centerF j) ≠ 0)
    (hProdF : fb.map ψb = f'.map ψ * ∏ j, centerF j)
    (hProdG : gb.map ψb = g'.map ψ * ∏ j, centerG j) :
    BaseFactorMultiplicityData f g := by
  apply eulerDescentData_of_products ι hι ψ hψ f' g' hf hg hf' hg' centerF centerG
    hCenterF hCenterG hRes
  intro hF hG
  exact productPairMultiplicity Yt hYt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY
    S Rb ιb hιb fb gb hfb hgb ψb _ _ hF hG hProdF hProdG

set_option cleanup.letToHave false in
/-- The quantified base multiplicity statement, named to elaborate its types separately from its proof. -/
private abbrev blowupEulerDescentDataStatement : Prop :=
  ∀ (Y Z : SmoothProjectiveComplexVariety)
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
        complexPointULiftToBetti (Varieties[Y,Z,I,r,hr,hcodim] w).over (φ w i).val)
    (hB : TripleRootProperty (smoothCenterBlowupVariety Y I r hr hcodim))
    (LInput : ℕ) (eInput : Module.Basis (Fin (LInput + 1)) ℂ Hℂ[Y]),
    letI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis eInput
    let CY := TauCeti.NovikovSeries
      (MvPowerSeries (Option {i : Fin (s 1 + 1) // m 1 < i.val}) ℂ)
      Effective[Y] (energyOnEffectiveNumericalClasses Y.structureMap (A 1))
    let κ := scalarFirstEulerOperator Y (A 1) (hA 1) (s 1) (m 1) (hms 1)
      (φ 1) (deg 1) (hφ 1) (hunit 1) (hdeg2 1) (hdeg 1) LInput eInput
    let hκ := scalarFirstEulerOperator_invariant Y (A 1) (hA 1) (s 1) (m 1) (hms 1)
      (φ 1) (deg 1) (hφ 1) (hunit 1) (hdeg2 1) (hdeg 1) LInput eInput
    let f : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY) (transportedHodgeSpaces Y).1 κ hκ.1
    let g : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY) (transportedHodgeSpaces Y).2 κ hκ.2
    BaseFactorMultiplicityData (C := CY) f g

/-- For the fixed base data, the two Euler block factorizations and the matching initial
resultants give the coefficient and multiplicity data consumed by base factor descent. -/
private theorem blowupEulerDescentData : blowupEulerDescentDataStatement := by
  intro Y Z instCY instCZ I instI instS r hr hcodim A hA L φQ s m hms φ deg
    hφ hunit hdeg2 hdeg eZ n hn hnZ hrn eQ hQ hunitQ H hH idx hidx0 hidxdeg hidxφ hB LInput eInput
  classical
  let W := Varieties[Y,Z,I,r,hr,hcodim]
  haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis eInput
  refine @blowupEulerPolynomialComparison Y Z instCY instCZ I instI instS r hr hcodim
    A hA L φQ s m hms φ deg hφ hunit hdeg2 hdeg eZ n hn hnZ hrn eQ hQ hunitQ
    H hH idx hidx0 hidxdeg hidxφ _ (fun Rb R S [instRb : CommRing Rb] [instR : CommRing R]
      [instRing : CommRing S] [instDomain : IsDomain S] [instAlg : Algebra ℚ S]
      ιb ι hιb hι ψb ψ hψ fb gb fy gy hfb hgb hfy hgy hMonicF hMonicG
      centerF centerG hCenterF hCenterG hRes hProdF hProdG => ?_)
  let e (w : Fin 3) := (quantumPoincareBasis (W w) (φQ w)).1
  have hEuler := scalarFirstEulerOperator_basis_independent
    Y (A 1) (hA 1) (s 1) (m 1) (hms 1) (φ 1) (deg 1)
      (hφ 1) (hunit 1) (hdeg2 1) (hdeg 1) (L 1) LInput (e 1) eInput
  exact eulerDescentData_of_blowupProducts (C := Novikov[Y,A 1,s 1,m 1]) (W 0) hB (A 0) (hA 0) (s 0) (m 0) (hms 0)
    (φ 0) (deg 0) (hφ 0) (hunit 0) (hdeg2 0) (hdeg 0) (L 0) (e 0)
    ιb hιb fb gb hfb hgb ψb ι hι ψ hψ fy gy
    (hfy.trans (baseChangeCharpoly_eq_of_operator_eq (transportedHodgeSpaces Y).1 _ _ hEuler))
    (hgy.trans (baseChangeCharpoly_eq_of_operator_eq (transportedHodgeSpaces Y).2 _ _ hEuler))
    hMonicF hMonicG centerF centerG hCenterF hCenterG hRes hProdF hProdG

/-- Let `Y` be a smooth connected projective complex variety and `Z ⊂ Y` a smooth connected
closed subscheme of codimension `r ≥ 2` at every point (codimension measured, as in
`connected_center_reduction`, by coheights in `Z` and in `Y`). Let `Zv` and `Yt` be the
bundled smooth projective varieties carried by `Z` and by the blowup `Bl_Z Y` (isomorphisms
over `Spec ℂ` with the subscheme and with the library blowup). If `Bl_Z Y` has the Euler triple-root property `P`, then so does `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_descent"]
theorem blowupDescent
    (Y Zv Yt : SmoothProjectiveComplexVariety)
    [ConnectedSpace Y.scheme] [ConnectedSpace Zv.scheme]
    (Z : Y.scheme.IdealSheafData)
    (hcodim : ∀ z : Z.subscheme, ∃ m r : ℕ, 2 ≤ r ∧
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z))
    (eZ : Zv.scheme ≅ Z.subscheme)
    (heZ : eZ.hom ≫ Z.subschemeι ≫ Y.structureMap = Zv.structureMap)
    (eY : Yt.scheme ≅ Z.blowUp)
    (heY : eY.hom ≫ Z.blowUpπ ≫ Y.structureMap = Yt.structureMap)
    (hYt : TripleRootProperty Yt) :
    TripleRootProperty Y := by

  classical
  obtain ⟨hI, hS, n, r, hr, hc, hrn, hn, hnZ, _, ⟨eCenter⟩, ⟨eBlowup⟩⟩ :=
    smoothBlowupPresentation_of_pointwiseCodimension Y Zv Yt Z hcodim eZ heZ eY heY
  letI := hI
  letI := hS
  let B := smoothCenterBlowupVariety Y Z r hr hc
  have hB : TripleRootProperty B :=
    isomorphismInvariance Yt B ((Over.forget _).mapIso eBlowup) (Over.w eBlowup.hom) hYt
  let W := Varieties[Y,Zv,Z,r,hr,hc]
  refine baseFactorMultiplicity Y ?_
  intro AY hAY sY mY hmY φY dY hφY huY hdY hhY LInput eInput
  obtain ⟨AB, hAB, sB, mB, hmB, φB, dB, hφB, huB, hdB, hhB, _, _, _⟩ :=
    tripleRootProperty_data_exists B
  obtain ⟨AC, hAC, sC, mC, hmC, φC, dC, hφC, huC, hdC, hhC, _, _, _⟩ :=
    tripleRootProperty_data_exists Zv
  let A : ∀ w, InvertibleSheaf (W w).scheme := Fin.cases AB (Fin.cases AY (Fin.cases AC (fun i => i.elim0)))
  let hA : ∀ w, IsAmple (W w).scheme (A w) := Fin.cases hAB (Fin.cases hAY (Fin.cases hAC (fun i => i.elim0)))
  let s : Fin 3 → ℕ := ![sB, sY, sC]
  let m : Fin 3 → ℕ := ![mB, mY, mC]
  let hms : ∀ w, m w ≤ s w := Fin.cases hmB (Fin.cases hmY (Fin.cases hmC (fun i => i.elim0)))
  let φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (W w)).1.1 :=
    Fin.cases φB (Fin.cases φY (Fin.cases φC (fun i => i.elim0)))
  let deg : ∀ w, Fin (s w + 1) → ℕ := Fin.cases dB (Fin.cases dY (Fin.cases dC (fun i => i.elim0)))
  have hφ : ∀ w j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (W w) p)),
      deg w j = 2 * p ∧
        (φ w j).val = DirectSum.of _ (2 * p) ((complexCoefficients (W w).analyticPoint (2 * p)).1.1 u) :=
    Fin.cases hφB (Fin.cases hφY (Fin.cases hφC (fun i => i.elim0)))
  have hu : ∀ w, (φ w 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (W w).analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (W w).analyticPoint))) :=
    Fin.cases huB (Fin.cases huY (Fin.cases huC (fun i => i.elim0)))
  have hd : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2 :=
    Fin.cases hdB (Fin.cases hdY (Fin.cases hdC (fun i => i.elim0)))
  have hh : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k :=
    Fin.cases hhB (Fin.cases hhY (Fin.cases hhC (fun i => i.elim0)))
  have hConnected : ∀ w, ConnectedSpace (W w).scheme :=
    Fin.cases (inferInstanceAs (ConnectedSpace B.scheme))
      (Fin.cases (inferInstanceAs (ConnectedSpace Y.scheme))
        (Fin.cases (inferInstanceAs (ConnectedSpace Zv.scheme)) (fun i => i.elim0)))
  have hAdapted (w : Fin 3) :=
    @exists_hodgeAdaptedRationalBasis_extending (W w) (hConnected w)
      (s w) (φ w) (deg w) (hφ w) (hu w)
  obtain ⟨LB, hsB, φQB, eQB, hQB, huQB, hHB, hdegB, hvecB⟩ := hAdapted 0
  obtain ⟨LY, hsY, φQY, eQY, hQY, huQY, hHY, hdegY, hvecY⟩ := hAdapted 1
  obtain ⟨LC, hsC, φQC, eQC, hQC, huQC, hHC, hdegC, hvecC⟩ := hAdapted 2
  let L : Fin 3 → ℕ := ![LB, LY, LC]
  have hs : ∀ w, s w ≤ L w :=
    Fin.cases hsB (Fin.cases hsY (Fin.cases hsC (fun i => i.elim0)))
  let φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[W w] :=
    Fin.cases φQB (Fin.cases φQY (Fin.cases φQC (fun i => i.elim0)))
  let eQ : ∀ w, Fin (L w + 1) → ℕ :=
    Fin.cases eQB (Fin.cases eQY (Fin.cases eQC (fun i => i.elim0)))
  have hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a :=
    Fin.cases hQB (Fin.cases hQY (Fin.cases hQC (fun i => i.elim0)))
  have huQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (W w).over))) :=
    Fin.cases huQB (Fin.cases huQY (Fin.cases huQC (fun i => i.elim0)))
  let emb (w : Fin 3) : Fin (s w + 1) ↪ Fin (L w + 1) :=
    Fin.castLEEmb (Nat.add_le_add_right (hs w) 1)
  let H (w : Fin 3) := Finset.univ.map (emb w)
  let idx (w : Fin 3) : Fin (s w + 1) ≃ H w :=
    (Equiv.subtypeUnivEquiv (fun i : Fin (s w + 1) => Finset.mem_univ i)).symm.trans
      (Finset.equivMap (emb w) Finset.univ)
  have hH : ∀ w, IsHodgeAdaptedBasis (W w) (φQ w) (H w) :=
    Fin.cases hHB (Fin.cases hHY (Fin.cases hHC (fun i => i.elim0)))
  have hdeg : ∀ w i, eQ w (idx w i).1 = deg w i :=
    Fin.cases hdegB (Fin.cases hdegY (Fin.cases hdegC (fun i => i.elim0)))
  have hvec : ∀ w i, (quantumPoincareBasis (W w) (φQ w)).1 (idx w i).1 =
      complexPointULiftToBetti (W w).over (φ w i).val :=
    Fin.cases hvecB (Fin.cases hvecY (Fin.cases hvecC (fun i => i.elim0)))
  have hData := blowupEulerDescentData Y Zv Z r hr hc A hA L φQ s m hms φ deg
    hφ hu hd hh eCenter n hn hnZ hrn eQ hQ huQ H hH idx (fun _ => rfl) hdeg hvec hB LInput eInput
  unfold BaseFactorMultiplicityData at hData
  exact hData

end HodgeAtoms
