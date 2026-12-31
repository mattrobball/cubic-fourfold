module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_geometry

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_consumer
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry Polynomial
open scoped DirectSum Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration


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
/-- The common blowup Euler comparison, with injectivity of the very source map
used in the two factorizations. -/
@[blueprint "blowup_euler_comparison_with_source"]
theorem blowupEulerComparisonWithSource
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
    (consume : BlowupEulerComparisonConsumer Y Z I r hr hcodim A hA L φQ
      s m hms φ deg hφ hunit hdeg2 hdeg P) : P := by
  let jQ (w : Fin 3) (i : Fin (L w + 1)) : {a : ℕ // 0 < a} :=
    ⟨3 * i.val + w.val + 1, by omega⟩
  let degreeAt (w : Fin 3) (i : ℕ) : ℕ :=
    if h : i < L w + 1 then eQ w ⟨i, h⟩ else 0
  let db (k : {a : ℕ // 0 < a}) : ℕ :=
    degreeAt ⟨(k.val - 1) % 3, Nat.mod_lt _ (by decide)⟩ ((k.val - 1) / 3)
  have hjQ (w : Fin 3) : StrictMono (jQ w) := by
    intro i j hij
    change 3 * i.val + w.val + 1 < 3 * j.val + w.val + 1
    exact Nat.add_lt_add_right
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij (by decide)) w.val) 1
  have hjdeg (w : Fin 3) (i : Fin (L w + 1)) : db (jQ w i) = eQ w i := by
    have hw : (⟨(3 * i.val + w.val + 1 - 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = w := by
      apply Fin.ext
      change (3 * i.val + w.val + 1 - 1) % 3 = w.val
      omega
    have hi : (3 * i.val + w.val + 1 - 1) / 3 = i.val := by omega
    change degreeAt ⟨(3 * i.val + w.val + 1 - 1) % 3, Nat.mod_lt _ (by decide)⟩
      ((3 * i.val + w.val + 1 - 1) / 3) = eQ w i
    rw [hw, hi]
    exact dif_pos i.isLt
  refine withBlowupEulerComparisonGeometry Y Z I r hr hcodim A hA L φQ eZ n hn hnZ hrn eQ hQ hunitQ
    db jQ hjQ hjdeg (H 0) ?_
  intro gKir hKir geom hg ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt grading _ _ 𝒜 _ fil
    τA z a Q b hpres ops hb hstruct σ₀ hσ _hσcont _hσcoef _hσker N hN hdiv hdivRam
  exact blowupEulerComparisonFromGeometry Y Z I r hr hcodim A hA L φQ
    eZ n hn hnZ hrn eQ hQ hunitQ H hH s m hms deg hdeg2 hdeg idx hidx0 hidxdeg
    φ hφ hunit hidxφ geom ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt
    db grading 𝒜 fil gKir hKir hg jQ hjQ hjdeg τA z a Q b hpres ops hb hstruct
    σ₀ hσ N hN hdiv hdivRam consume

end HodgeAtoms
