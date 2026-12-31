module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_consumer
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal

public section
open Polynomial

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

local notation "Acoef[" X "," I "," r "," hr "," hc "," g "," ω "," l "," hl "," lt "," hlt "," d "]" =>
  (blowupCoefficientRings (K := ℂ) ℂ (X).over I r hr hc
    (standardProjectiveLineScalingAction Base) g ω l hl lt hlt d).2.2.2.1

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

local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))

local notation "Novikov[" X "," L "," s "," m "]" =>
  TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    Effective[X] (energyOnEffectiveNumericalClasses (X).structureMap L)

local notation "Hℂ[" W "]" =>
  (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (W).over)) n)

attribute [local irreducible] scalarFirstEulerOperator transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti
attribute [local irreducible] energyOnEffectiveNumericalClasses



set_option cleanup.letToHave false in
/-- Use one Hodge-equivariant Iritani decomposition for both coefficient comparisons. -/
@[blueprint "blowup_euler_comparison_from_geometry"]
theorem blowupEulerComparisonFromGeometry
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
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (eQ : ∀ w, Fin (L w + 1) → ℕ)
    (hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a)
    (hunitQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (Varieties[Y,Z,I,r,hr,hcodim] w).over))))
    (H : ∀ w, Finset (Fin (L w + 1)))
    (hH : ∀ w, IsHodgeAdaptedBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w) (H w))
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hdeg2 : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hdeg : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (idx : ∀ w, Fin (s w + 1) ≃ H w)
    (hidx0 : ∀ w, (idx w 0).1 = 0)
    (hidxdeg : ∀ w i, eQ w (idx w i).1 = deg w i)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (Varieties[Y,Z,I,r,hr,hcodim] w)).1.1)
    (hφ : ∀ w j, ∃ (p : ℕ)
        (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (Varieties[Y,Z,I,r,hr,hcodim] w) p)),
        deg w j = 2 * p ∧
          (φ w j).val = DirectSum.of _ (2 * p)
            ((complexCoefficients (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint (2 * p)).1.1 u))
    (hunit : ∀ w, (φ w 0).val = DirectSum.of _ 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (Varieties[Y,Z,I,r,hr,hcodim] w).analyticPoint))))
    (hidxφ : ∀ w i,
      (quantumPoincareBasis (Varieties[Y,Z,I,r,hr,hcodim] w) (φQ w)).1 (idx w i).1 =
        complexPointULiftToBetti (Varieties[Y,Z,I,r,hr,hcodim] w).over (φ w i).val)
    (g : degenerationGeometry Y.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
    (NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓY : ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓY : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓY x)
    (hiY : ℓY ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
    (ℓYt : ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓYt : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓYt x)
    (hiYt : ℓYt ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
    (db : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) [GradedRing grading]
    [SupercommutativeAlgebra Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] grading]
    (𝒜 : ZMod 2 → Submodule ℂ Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (gKir : degenerationGeometry Y.over I
        ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (jQ : ∀ w, Fin (L w + 1) → {i : ℕ // 0 < i})
    (hjQ : ∀ w, StrictMono (jQ w))
    (hjdeg : ∀ w i, db (jQ w i) = eQ w i)
    (τA : TopologicalSpace Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]) (z a : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (b : {i : ℕ // 0 < i} → Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω NZ hNZ (A 2) (hA 2)
        (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) db (jQ 2) (hjQ 2).injective (hjdeg 2)
        ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
    (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
    (hstruct : IsActualConeBulkStructure
            (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) g ω db).2.2.2
            (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
            grading 𝒜 F)
    (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ]
      Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (hσ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀ (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k))
    (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N)
    (hdivRam : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N)
    {P : Prop}
    (consume : BlowupEulerComparisonConsumer Y Z I r hr hcodim A hA L φQ
      s m hms φ deg hφ hunit hdeg2 hdeg P) : P := by
  have hDecomp :=
    decompositionHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir hg
      (A 1) (hA 1) (A 0) (hA 0)
      (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1) (hjdeg 1)
      (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0) (hjdeg 0)
      (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
      (jQ 2) (hjQ 2) (hjdeg 2)
      τA z a Q b hpres ops hb n hn hnZ hrn hstruct
  obtain ⟨sYt, D, hsYt, hConn, hHom, hFive, hInit, hJac, hXY, hEquiv, hRam⟩ := hDecomp
  have hFixed := hodgeFixedDecomposition Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir hg
    (A 1) (hA 1) (A 0) (hA 0)
    (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
    (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
    (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2)
    (jQ 2) (hjQ 2).injective (hjdeg 2)
    τA z a Q b hpres ops hb n hn hnZ hrn hstruct D hJac hEquiv
    (H 0) (H 1) (H 2) (hH 0) (hH 1) (hH 2) σ₀ hσ
  refine withBlowupEulerComparisonCoefficients Y Z I r hr hcodim A hA L φQ eZ
    n hn hnZ hrn eQ hQ hunitQ H hH s m hms deg hdeg2 hdeg idx hidx0 hidxdeg
    g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct
    gKir hKir hg jQ hjQ hjdeg τA z a Q b hpres ops hb
    sYt hsYt D hConn hXY hEquiv σ₀ N hN hdiv hRam hHom hFive hInit hJac hσ hdivRam ?_
  intro ψt ψy ψz heven τ ς cy cz pairing hInjectiveT hInjectiveY
    hPairing hParameters hSource hBase hCenter
  refine blowupEulerComparisonFromMaps Y Z I r hr hcodim A hA L φQ eZ
    n hn hnZ hrn eQ hQ hunitQ H hH s m hms deg hdeg2 hdeg idx hidx0 hidxdeg
    φ hφ hunit hidxφ g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F hstruct
    gKir hKir hg jQ hjQ hjdeg τA z a Q b hpres ops hb
    sYt hsYt D hConn hXY hEquiv σ₀ N hN hdiv hRam hFive hInit hσ hdivRam hFixed
    ψt ψy ψz heven τ ς cy cz pairing hInjectiveT hInjectiveY
    hPairing hParameters hSource hBase hCenter ?_
  apply consume

end

end HodgeAtoms
