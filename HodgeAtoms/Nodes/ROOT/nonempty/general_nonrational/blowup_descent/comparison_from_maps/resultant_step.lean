module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_at_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps.initial_continuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps.translated_bulk_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps.coefficient_rings_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_from_maps.translated_equal_subrings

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
/-- Apply the initial resultant theorem to the certified base and center coefficient maps and
hand the lifts to the rest of the continuation. -/
theorem comparisonMapsResultantStep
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
(hstruct : IsActualConeBulkStructure
        (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.2.2
        (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
        grading 𝒜 F)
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
    (ops : @LaurentConeBulkOperators Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] _ _ τA _ _ db z a Q b)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω NZ hNZ (A 2) (hA 2)
        (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) db (jQ 2) (hjQ 2).injective (hjdeg 2)
        ℓY hℓY ℓYt hℓYt τA z a Q b)
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
        (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct)
    (hEquiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0)
        (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0)
        (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2)
        τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (σ₀ : Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db] →ₐ[ℂ] Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db])
    (N : ℕ) (hN : 0 < N)
    (hFive : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0) (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0) (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct D)
    (hInit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir (A 1) (hA 1) (A 0) (hA 0) (L 1) (φQ 1) (eQ 1) (hQ 1) (hunitQ 1) (jQ 1) (hjQ 1).injective (hjdeg 1)
        (L 0) (φQ 0) (eQ 0) (hQ 0) (hunitQ 0) (jQ 0) (hjQ 0).injective (hjdeg 0) (A 2) (hA 2) (L 2) (φQ 2) (eQ 2) (hQ 2) (hunitQ 2) (jQ 2) (hjQ 2).injective (hjdeg 2) hg hstruct D)
    (hσ₀ : @IsBulkFreeSubstitution Acoef[Y,I,r,hr,hcodim,g,ω,ℓY,hℓY,ℓYt,hℓYt,db]
      _ _ τA _ _ db z a Q b ops σ₀ (fun k => if ∃ α ∉ H 0, jQ 0 α = k then 0 else b k))
    (hdivRam : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N)
    (ψy : (EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1]).polynomial
    →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (ψz : Fin (r - 1) → (EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2]).polynomial
    →+* MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (heven : ∀ i : Fin (s 0 + 1), Even (db (jQ 0 (idx 0 i).1)))
    (τ : Fin (s 1 + 1) → MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (ς : Fin (r - 1) → Fin (s 2 + 1) → MvPowerSeries (Fin (s 0 + 1)) NovikovLaurent[Y,A 1])
    (cy : Fin (m 1) → ℂ) (cz : Fin (r - 1) → Fin (m 2) → ℂ)
    (pairing : ∀ w, Fin (m w) → Effective[Varieties[Y,Z,I,r,hr,hcodim] w] →+ ℂ)
    (hPairing :
      let W := Varieties[Y,Z,I,r,hr,hcodim]
      let M (w : Fin 3) := ↥(effectiveNumericalCurveClasses (W w).structureMap)
      let divIdx (w : Fin 3) (i : Fin (m w)) : Fin (s w + 1) := ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms w))⟩
      let T (w : Fin 3) := TopCat.of (ComplexPoint (W w).over)
      let divisor (w : Fin 3) (i : Fin (m w)) := rationalToComplexCohomology (T w) 2
        ((cochainModelComparison ℚ (T w) 2).hom
          ((φQ w (idx w (divIdx w i)).1) 2))
      let cycle (w : Fin 3) : oneCycleGroup (W w).scheme →+ Singular.Homology ℚ (T w) 2 :=
        let chow := (cycleClass (X := (W w).scheme) (k := 1)).comp
          (AddSubgroup.inclusion (show oneCycleGroup (W w).scheme ≤ cyclesOfDimension (W w).scheme 1
            from fun _ h => mem_cyclesOfDimension_iff.mpr
              (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
        letI : LocallyOfFiniteType ((W w).over.left ↘ Base) :=
          show LocallyOfFiniteType (W w).structureMap from inferInstance
        letI : IsLocallyNoetherian (W w).over.left :=
          LocallyOfFiniteType.isLocallyNoetherian (W w).over.hom
        (projectiveCycleClass (W w).over 1).toAddMonoidHom.comp
          ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
      (∀ w i (β : M w) (u : oneCycleGroup (W w).scheme),
          QuotientAddGroup.mk u = β.1 →
            pairing w i β = mixedKroneckerPairing ℂ (T w) 2 (divisor w i) (cycle w u)))
    (hParameters :
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      let e := ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
      let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
      let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
      let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
        fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
      let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
      let emb : MY →+ ((oneCycleGroup Y.over.left ⧸
        (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) × (Fin 3 → ℤ)) :=
        (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
      let bulkCoord (i : Fin (s 0 + 1)) := jQ 0 (idx 0 i).1
      (∀ i, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energyY bulkCoord heven
          (e (σ₀ (D.1.1.1 (idx 1 i).1))) (τ i)) ∧
        (∀ j i, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
          tc.2.2.2 lc (N / 𝔰) emb energyY bulkCoord heven
          (e ((D.2.1 j).1.1 (idx 2 i).1)) (ς j i)))
    (hBase :
      let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
      let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
      let divIdx (i : Fin (m 1)) : Fin (s 1 + 1) :=
        ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms 1))⟩
      let bulkIdx (i : Option {j : Fin (s 1 + 1) // m 1 < j.val}) : Fin (s 1 + 1) :=
        Option.elim' 0 Subtype.val i
      IsTranslatedEulerCoefficientMap energyY energyY EulerRings[Y,A 1,hA 1,s 1,m 1,hms 1,hdeg 1].polynomial
          (AddMonoidHom.id MY) 0 (pairing 1)
          (τ ∘ bulkIdx) (τ ∘ divIdx) cy ψy)
    (hCenter :
      let energyY := energyOnEffectiveNumericalClasses Y.structureMap (A 1)
      let divIdx (i : Fin (m 2)) : Fin (s 2 + 1) :=
        ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (hms 2))⟩
      let bulkIdx (i : Option {j : Fin (s 2 + 1) // m 2 < j.val}) : Fin (s 2 + 1) :=
        Option.elim' 0 Subtype.val i
      let iZ : Z.scheme ⟶ Y.scheme := eZ.hom.left ≫ I.subschemeι
      letI : IsClosedImmersion iZ := show IsClosedImmersion (eZ.hom.left ≫ I.subschemeι) from inferInstance
      let hiZ : iZ ≫ Y.structureMap = Z.structureMap :=
        (Category.assoc _ _ _).trans (Over.w eZ.hom)
      let pushZ : Effective[Z] →+ Effective[Y] := numericalInclusionPushforward (Z := Z) (Y := Y) iZ hiZ
      let ρ : Effective[Z] →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj NZ)).comp
        (effectiveNumericalCurveClasses Z.over.hom).subtype
      (∀ j, IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses (Z).structureMap (A 2)) energyY EulerRings[Z,A 2,hA 2,s 2,m 2,hms 2,hdeg 2].polynomial
          pushZ ((N / (r - 1)) • ρ) (pairing 2)
          (ς j ∘ bulkIdx) (ς j ∘ divIdx) (cz j) (ψz j)))
    {P : Prop}
    (consume :
      let W := Varieties[Y,Z,I,r,hr,hcodim]
      let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hdeg w]
      BlowupComparisonInitialContinuation Y Z I r hr hcodim A hA L φQ
        s m hms φ deg hφ hunit hdeg2 hdeg P
        (ψy.comp (Subring.inclusion (rings 1).finiteHomogeneous_le_polynomial))
        (fun j => (ψz j).comp (Subring.inclusion (rings 2).finiteHomogeneous_le_polynomial))
) : P := by
  classical
  obtain rfl : TopologicalSpace.dim Y.scheme = n := by
    let : SmoothOfRelativeDimension n Y.structureMap := hn
    exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq Y.structureMap n
  have hZn : SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme - r) Z.structureMap := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme - r) Z.over.hom
    have hi : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
    rw [← hi]
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := TopologicalSpace.dim Y.scheme - r) (f := eZ.hom.left)
        (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
  have hdimZ : TopologicalSpace.dim Z.scheme = TopologicalSpace.dim Y.scheme - r := by
    let := hZn
    exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq Z.structureMap
      (TopologicalSpace.dim Y.scheme - r)
  have hmsY : m 1 ≤ s 1 := hms 1
  have hmsZ : m 2 ≤ s 2 := hms 2
  let kY : {i : Fin (s 1 + 1) // m 1 < i.val} → ℕ := fun i => (hdeg 1 i.1 i.2).choose
  have hkY : ∀ i, 2 ≤ kY i := fun i => (hdeg 1 i.1 i.2).choose_spec.1
  let kZ : {i : Fin (s 2 + 1) // m 2 < i.val} → ℕ := fun i => (hdeg 2 i.1 i.2).choose
  have hkZ : ∀ i, 2 ≤ kZ i := fun i => (hdeg 2 i.1 i.2).choose_spec.1
  have hidxYdiv : ∀ j : Fin (m 1), eQ 1 (idx 1 ⟨j.1 + 1, by omega⟩).1 = 2 := by
    intro j
    have h : j.1 + 1 < s 1 + 1 := Nat.succ_lt_succ (j.isLt.trans_le hmsY)
    exact (hidxdeg 1 ⟨j.1 + 1, h⟩).trans (hdeg2 1 ⟨j.1 + 1, h⟩ (Nat.succ_pos j.1) j.isLt)
  have hidxYhigh : ∀ i : {i : Fin (s 1 + 1) // m 1 < i.val}, eQ 1 (idx 1 i.1).1 = 2 * kY i :=
    fun i => (hidxdeg 1 i.1).trans (hdeg 1 i.1 i.2).choose_spec.2
  have hidxZdiv : ∀ j : Fin (m 2), eQ 2 (idx 2 ⟨j.1 + 1, by omega⟩).1 = 2 := by
    intro j
    have h : j.1 + 1 < s 2 + 1 := Nat.succ_lt_succ (j.isLt.trans_le hmsZ)
    exact (hidxdeg 2 ⟨j.1 + 1, h⟩).trans (hdeg2 2 ⟨j.1 + 1, h⟩ (Nat.succ_pos j.1) j.isLt)
  have hidxZhigh : ∀ i : {i : Fin (s 2 + 1) // m 2 < i.val}, eQ 2 (idx 2 i.1).1 = 2 * kZ i :=
    fun i => (hidxdeg 2 i.1).trans (hdeg 2 i.1 i.2).choose_spec.2
  have hInitial := initialResultant
    (Y := Y) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (g := g) (ω := ω) (Nvec := NZ) (hNvec := hNZ)
    (ℓY := ℓY) (hℓY := hℓY) (hiY := hiY)
    (ℓYt := ℓYt) (hℓYt := hℓYt) (hiYt := hiYt) (db := db)
    (grading := grading) (𝒜 := 𝒜) (F := F)
    (gKir := gKir) (hKir := hKir) (hg := hg)
    (AY := A 1) (hAY := hA 1) (AYt := A 0) (hAYt := hA 0)
    (LY := L 1) (φY := φQ 1) (eY := eQ 1) (hφY := hQ 1) (hunitY := hunitQ 1)
    (jY := jQ 1) (hjY := (hjQ 1).injective) (hdegreeY := hjdeg 1)
    (LYt := L 0) (φYt := φQ 0) (eYt := eQ 0) (hφYt := hQ 0) (hunitYt := hunitQ 0)
    (jYt := jQ 0) (hjYt := (hjQ 0).injective) (hdegreeYt := hjdeg 0)
    (AZ := A 2) (hAZ := hA 2)
    (LZ := L 2) (φZ := φQ 2) (eC := eQ 2) (hφZ := hQ 2) (hunitZ := hunitQ 2)
    (jZ := jQ 2) (hjZ := (hjQ 2).injective) (hdZ := hjdeg 2)
    (τA := τA) (z := z) (a := a) (Q := Q) (b := b) (hpres := hpres) (ops := ops)
    (n := TopologicalSpace.dim Y.scheme) (hn := hn) (hnZ := hnZ) (hrn := hrn)
    (hstruct := hstruct) (D := D) (h5 := hFive) (hInit := hInit) (hH := hEquiv)
    (SYt := H 0) (SY := H 1) (SZ := H 2)
    (hSYt := hH 0) (hSY := hH 1) (hSZ := hH 2)
    (σ₀ := σ₀) (hσ₀ := hσ₀)
    (m := m 1) (s := s 1) (hms := hms 1) (k := kY) (hk := hkY)
    (idxY := idx 1) (hidxY0 := hidx0 1) (hidxYdiv := hidxYdiv) (hidxYhigh := hidxYhigh)
    (V := Fin (s 0 + 1)) (idxYt := idx 0)
    (N := N) (hN := hN) (hdiv := hdivRam)
    (mZ := m 2) (sZ := s 2) (hmZ := hms 2) (kZ := kZ) (hkZ := hkZ)
    (idxZ := idx 2) (hidxZ0 := hidx0 2) (hidxZdiv := hidxZdiv) (hidxZhigh := hidxZhigh)
    (φHY := φ 1) (degHY := deg 1) (hφHY := hφ 1) (hunitHY := hunit 1)
    (hdeg2HY := hdeg2 1) (hdegHY := fun i => (hidxdeg 1 i).symm)
    (hbasisHY := fun i => (hidxφ 1 i).symm)
    (φHZ := φ 2) (degHZ := deg 2) (hφHZ := hφ 2) (hunitHZ := hunit 2)
    (hdeg2HZ := hdeg2 2) (hdegHZ := fun i => (hidxdeg 2 i).symm)
    (hbasisHZ := fun i => (hidxφ 2 i).symm)
  refine Exists.elim hInitial (fun ev hInitial => ?_)
  refine Exists.elim hInitial (fun gInit hInitial => ?_)
  refine Exists.elim hInitial (fun fInit hInitial => ?_)
  let : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
  let : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme - r) (Z.scheme ↘ Base) := hZn
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) (Z.scheme ↘ Base) :=
    show SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) Z.structureMap from inferInstance
  have hRings := coefficientRings_subrings_congr (F := ℂ) Z.scheme
    (TopologicalSpace.dim Y.scheme - r) (TopologicalSpace.dim Z.scheme) hdimZ.symm
    (A 2) (hA 2) ℂ (m 2) (s 2) (hms 2) kZ hkZ
  refine Exists.elim (IsTranslatedEulerCoefficientMap.exists_on_equal_subrings
    hRings.1 hRings.2
    (coefficientRings (F := ℂ) Z.scheme (TopologicalSpace.dim Z.scheme) (A 2) (hA 2) ℂ
      (m 2) (s 2) (hms 2) kZ hkZ).finiteHomogeneous_le_polynomial
    (coefficientRings (F := ℂ) Z.scheme (TopologicalSpace.dim Y.scheme - r) (A 2) (hA 2) ℂ
      (m 2) (s 2) (hms 2) kZ hkZ).finiteHomogeneous_le_polynomial
    hCenter) (fun ψ0 h0 => ?_)
  refine Exists.elim (h0.2 fInit) (fun fDim hfDim => ?_)
  refine consume gInit fDim hInitial.2.1 (hfDim.1.trans hInitial.2.2.1) (fun j => ?_)
  dsimp only
  rw [hfDim.2 j]
  exact (hInitial.2.2.2 heven τ ς cy cz (pairing 1) (pairing 2) ψy ψ0
    (fun j β u h => hPairing 1 j β u h)
    (fun j δ u h => hPairing 2 j δ u h)
    hParameters.1 hParameters.2 (hBase.congr_bulk (fun v => by cases v <;> rfl)) h0.1 j).2.2.2.2

end

end HodgeAtoms
