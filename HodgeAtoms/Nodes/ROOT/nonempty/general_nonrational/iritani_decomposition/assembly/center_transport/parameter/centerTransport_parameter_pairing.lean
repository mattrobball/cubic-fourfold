module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.curve_monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.linear_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.transport_linear_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.novikov_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.correlator_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.bulk_correlator_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.quantum_poincare_basis_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.quantum_poincare_basis_pairing_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.cycle_class_map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.Chow.Pushforward
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api.cycles_of_dimension

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms


open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open TauCeti.AlgebraicGeometry.Chow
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
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- The numerical pairings on the two models of the center agree under the transported curve-class
equivalence. -/
lemma centerTransport_parameter_pairing
    (LZ : ℕ)
    (eS : cn.1.scheme ≅ Z.scheme)
    (heS : eS.hom ≫ Z.over.hom = cn.1.over.hom)
    (eCurve : effectiveNumericalCurveClasses cn.1.over.hom ≃+
      effectiveNumericalCurveClasses Z.over.hom)
    (heCurve :
      letI : CompactSpace cn.1.scheme := QuasiCompact.compactSpace_of_compactSpace cn.1.over.hom
      letI : CompactSpace Z.scheme := QuasiCompact.compactSpace_of_compactSpace Z.over.hom
      ∀ (x : cn.1.scheme) (hx : Order.height x = 1) (hx' : Order.height (eS.hom.base x) = 1)
        (hmem : QuotientAddGroup.mk'
          (⨅ L : InvertibleSheaf cn.1.scheme,
            (oneCyclePairing cn.1.over.hom L).ker)
          ((curveEquivalence cn.1.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
          effectiveNumericalCurveClasses cn.1.over.hom),
        (eCurve ⟨_, hmem⟩).1 =
          QuotientAddGroup.mk'
            (⨅ L' : InvertibleSheaf Z.scheme,
              (oneCyclePairing Z.over.hom L').ker)
            ((curveEquivalence Z.scheme).symm (Finsupp.single ⟨eS.hom.base x, hx'⟩ 1)))
    (hHeight : ∀ x : cn.1.scheme, Order.height (eS.hom.base x) = Order.height x)
    (hres : ∀ x : cn.1.scheme, eS.hom.residueDegree x = 1)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ)
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφrel' : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (φZ i))
    [IsLocallyNoetherian cn.1.over.left]
    [IsLocallyNoetherian Z.over.left]
    [LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    [T2Space (ComplexPoint cn.1.over)]
    [T2Space (ComplexPoint Z.over)]
    [SecondCountableTopology (ComplexPoint cn.1.over)]
    [SecondCountableTopology (ComplexPoint Z.over)] :
    let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
        Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
      AddEquiv.toMultiplicative eCurve
    let divZ (t : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2}) :=
      let T := TopCat.of (ComplexPoint Z.over)
      let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φZ t.1)
      let xQ := (cochainModelComparison ℚ T 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint Z.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
    let divCn (t : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2}) :=
      let T := TopCat.of (ComplexPoint cn.1.over)
      let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φZ' t.1)
      let xQ := (cochainModelComparison ℚ T 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint cn.1.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
    let pairZ (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
        (c : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) : ℂ :=
      (numericalPairing Z.over (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
        (Multiplicative.toAdd c).1
    let pairCn (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
        (c : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom)) : ℂ :=
      (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)
        (Multiplicative.toAdd c).1
    (fun (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
      (d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) =>
        pairCn l (ê.symm d)) = pairZ := by
  classical
  letI : cn.1.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨cn.1.over.hom⟩
  letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Z.over.hom⟩
  haveI : IsLocallyNoetherian cn.1.over.left := inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
  haveI : LocallyOfFiniteType (cn.1.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType cn.1.over.hom)
  haveI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType cn.1.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom)
  haveI : T2Space (ComplexPoint cn.1.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen cn.1.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation
          (f := cn.1.over.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint cn.1.over) :=
    ComplexPoint.secondCountableTopology cn.1.over
  haveI : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
  haveI : LocallyOfFiniteType (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Z.over.hom)
  haveI : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Z.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  haveI : T2Space (ComplexPoint Z.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Z.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation
          (f := Z.over.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint Z.over) :=
    ComplexPoint.secondCountableTopology Z.over
  haveI : IsIso eS.hom := ⟨eS.inv, eS.hom_inv_id, eS.inv_hom_id⟩
  haveI : IsIso eS.inv := ⟨eS.hom, eS.inv_hom_id, eS.hom_inv_id⟩
  haveI : QuasiCompact eS.hom := quasiCompact_of_isIso eS.hom
  haveI : eS.hom.IsOver (Spec (CommRingCat.of ℂ)) :=
    (Scheme.Hom.isOver_iff (Spec (CommRingCat.of ℂ))).mpr (by
      show eS.hom ≫ Z.over.hom = cn.1.over.hom
      exact heS)
  letI : CompactSpace cn.1.scheme :=
    QuasiCompact.compactSpace_of_compactSpace cn.1.over.hom
  letI : CompactSpace Z.scheme :=
    QuasiCompact.compactSpace_of_compactSpace Z.over.hom
  haveI : IsProper eS.hom := by
    haveI h0 : IsProper (𝟙 cn.1.scheme) := by infer_instance
    have h := CategoryTheory.MorphismProperty.RespectsIso.postcomp
      (P := @AlgebraicGeometry.IsProper) eS.hom (𝟙 cn.1.scheme) h0
    simpa using h
  let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
      Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
    AddEquiv.toMultiplicative eCurve
  let divZ (t : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2}) :=
    let T := TopCat.of (ComplexPoint Z.over)
    let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φZ t.1)
    let xQ := (cochainModelComparison ℚ T 2).hom x
    let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
    let yLift := (complexCoefficients (ComplexPoint Z.over) 2).1.1 xLift
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
  let divCn (t : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2}) :=
    let T := TopCat.of (ComplexPoint cn.1.over)
    let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ T r)) 2 (φZ' t.1)
    let xQ := (cochainModelComparison ℚ T 2).hom x
    let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom xQ
    let yLift := (complexCoefficients (ComplexPoint cn.1.over) 2).1.1 xLift
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom yLift
  let pairZ (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
      (c : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) : ℂ :=
    (numericalPairing Z.over (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
      (Multiplicative.toAdd c).1
  let pairCn (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
      (c : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom)) : ℂ :=
    (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)
      (Multiplicative.toAdd c).1
  change (fun (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
      (d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) =>
        pairCn l (ê.symm d)) = pairZ
  -- The divisor class on the standard center is the pullback of the one on `Z`.
  have hdiv : ∀ l, divCn l = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over)) 2).hom (divZ l) := by
    intro l
    dsimp only [divCn, divZ]
    have hcomp : DirectSum.component ℚ ℕ
        (fun r => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) r)) 2 (φZ' l.1) =
        Singular.cohomologyMap ℚ 2
          (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))
          (DirectSum.component ℚ ℕ
            (fun r => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) r)) 2 (φZ l.1)) := by
      rw [hφrel' l.1]
      rfl
    rw [hcomp]
    exact singularCohomology2_iso_pullback cn.1 Z eS heS
      (DirectSum.component ℚ ℕ
        (fun r => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) r)) 2 (φZ l.1))
  funext l d
  dsimp only [pairCn, pairZ]
  set γC : effectiveNumericalCurveClasses cn.1.over.hom :=
    eCurve.symm (Multiplicative.toAdd d) with hγC
  have hsymm_toAdd : Multiplicative.toAdd (ê.symm d) = γC := rfl
  rw [hsymm_toAdd]
  have hmain : ∀ (z : oneCycleGroup cn.1.scheme ⧸
        (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker))
      (hz : z ∈ effectiveNumericalCurveClasses cn.1.over.hom),
      (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l) z =
        (numericalPairing Z.over (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
          (eCurve ⟨z, hz⟩).1 := by
    intro z hz
    rw [effectiveNumericalCurveClasses_eq] at hz
    rw [effectiveNumericalCurveClassesOverField_def] at hz
    induction hz using AddSubmonoid.closure_induction with
    | mem x hx =>
        obtain ⟨x₀, rfl⟩ := hx
        obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp x₀.property
        have hn' : n = 1 := Int.ofNat.inj hn
        have hx0 : Order.height x₀.val = 1 := by simpa [hn'] using hheight
        have hx0' : Order.height (eS.hom.base x₀.val) = 1 := (hHeight x₀.val).trans hx0
        let zrepC : oneCycleGroup cn.1.scheme :=
          (curveEquivalence cn.1.scheme).symm (Finsupp.single ⟨x₀.val, hx0⟩ 1)
        let zrepZ : oneCycleGroup Z.scheme :=
          (curveEquivalence Z.scheme).symm
            (Finsupp.single ⟨eS.hom.base x₀.val, hx0'⟩ 1)
        have hmemC : QuotientAddGroup.mk'
            (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker)
            zrepC ∈ effectiveNumericalCurveClasses cn.1.over.hom := by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact AddSubmonoid.subset_closure ⟨x₀, rfl⟩
        have heC : (eCurve ⟨QuotientAddGroup.mk'
            (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker)
            zrepC, hmemC⟩).1 =
            QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom B).ker)
              zrepZ :=
          heCurve x₀.val hx0 hx0' hmemC
        let singleCn : oneCycleGroup cn.1.scheme :=
          ⟨Function.locallyFinsuppWithin.single x₀.val (1 : ℤ),
            (oneCycleGroup_mem_iff _).mpr (fun y hy => by
              have hyx : y = x₀.val := by
                by_contra hne
                simp [Function.locallyFinsuppWithin.single_apply, hne] at hy
              exact hyx ▸ hx0)⟩
        let singleZn : oneCycleGroup Z.scheme :=
          ⟨Function.locallyFinsuppWithin.single (eS.hom.base x₀.val) (1 : ℤ),
            (oneCycleGroup_mem_iff _).mpr (fun y hy => by
              have hyx : y = eS.hom.base x₀.val := by
                by_contra hne
                simp [Function.locallyFinsuppWithin.single_apply, hne] at hy
              exact hyx ▸ hx0')⟩
        have hzrepC : zrepC = singleCn := by
          apply Subtype.ext
          exact curveEquivalence_symm_single_apply cn.1.scheme ⟨x₀.val, hx0⟩
        have hzrepZ : zrepZ = singleZn := by
          apply Subtype.ext
          exact curveEquivalence_symm_single_apply Z.scheme
            ⟨eS.hom.base x₀.val, hx0'⟩
        change (numericalPairing cn.1.over
            (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)
            (QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker)
              zrepC) =
          (numericalPairing Z.over
            (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
            (eCurve ⟨QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker)
              zrepC, hmemC⟩).1
        rw [heC]
        rw [show QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker)
              zrepC =
            QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom B).ker)
              singleCn from by rw [hzrepC],
          show QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom B).ker)
              zrepZ =
            QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom B).ker)
              singleZn from by rw [hzrepZ]]
        let sCn : cyclesOfDimension cn.1.scheme 1 :=
          ⟨Function.locallyFinsuppWithin.single x₀.val (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension
              (mem_pointsOfDimension.mpr ⟨1, hx0, rfl⟩)⟩
        let sZ : cyclesOfDimension Z.scheme 1 :=
          ⟨Function.locallyFinsuppWithin.single (eS.hom.base x₀.val) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension
              (mem_pointsOfDimension.mpr ⟨1, hx0', rfl⟩)⟩
        let aC : TensorProduct ℤ ℚ (ChowGroup cn.1.scheme 1) :=
          ((TensorProduct.mk ℤ ℚ (ChowGroup cn.1.scheme 1) 1).toAddMonoidHom)
            (TauCeti.AlgebraicGeometry.Chow.cycleClass sCn)
        let aZ : TensorProduct ℤ ℚ (ChowGroup Z.scheme 1) :=
          ((TensorProduct.mk ℤ ℚ (ChowGroup Z.scheme 1) 1).toAddMonoidHom)
            (TauCeti.AlgebraicGeometry.Chow.cycleClass sZ)
        have hpCn := (numericalPairing cn.1.over
          (TopologicalSpace.dim cn.1.over.left)).2.choose_spec.1 (divCn l) singleCn
        have hpZ := (numericalPairing Z.over
          (TopologicalSpace.dim Z.over.left)).2.choose_spec.1 (divZ l) singleZn
        have hpCnS : (numericalPairing cn.1.over
            (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)
            (QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf cn.1.scheme,
                (oneCyclePairing cn.1.over.hom B).ker) singleCn) =
            (numericalPairing cn.1.over
            (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)
            (QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf cn.1.scheme,
                (oneCyclePairing cn.1.over.hom B).ker) singleCn) := rfl
        have hpZS : (numericalPairing Z.over
            (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
            (QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf Z.scheme,
                (oneCyclePairing Z.over.hom B).ker) singleZn) =
            (numericalPairing Z.over
            (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
            (QuotientAddGroup.mk'
              (⨅ B : InvertibleSheaf Z.scheme,
                (oneCyclePairing Z.over.hom B).ker) singleZn) := rfl
        rw [hpCnS, hpCn, hpZS, hpZ]
        change mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint cn.1.over)) 2 (divCn l)
            ((projectiveCycleClass cn.1.over (1 : ℤ)).toAddMonoidHom aC) =
          mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z.over)) 2 (divZ l)
            ((projectiveCycleClass Z.over (1 : ℤ)).toAddMonoidHom aZ)
        have hcycZ : cyclesMap ℂ eS.hom sCn = sZ := by
          apply Subtype.ext
          have hmap := TauCeti.AlgebraicGeometry.Chow.cyclesMap_single ℂ eS.hom
            (HodgeAtoms.Chow.single_mem_cyclesOfDimension
              (mem_pointsOfDimension.mpr ⟨1, hx0, rfl⟩))
          rw [hmap]
          simp [hres x₀.val, sZ]
        have hchow_e : TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ eS.hom).toIntLinearMap aC = aZ := by
          have e1 : aC = (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass sCn := rfl
          rw [e1, TensorProduct.map_tmul]
          change (1 : ℚ) ⊗ₜ[ℤ]
              ((HodgeAtoms.Chow.ChowGroup.map ℂ eS.hom)
                (TauCeti.AlgebraicGeometry.Chow.cycleClass sCn)) =
            (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass sZ
          rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass eS.hom sCn, hcycZ]
        let p : cn.1.over ⟶ Z.over := Over.homMk eS.hom heS
        haveI : IsProper p.left := by
          change IsProper eS.hom
          infer_instance
        have hchow : TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap aC = aZ := by
          simpa [p] using hchow_e
        have hproj := projectiveCycleClass_map cn.1.over Z.over p 1 aC
        rw [hchow] at hproj
        have hproj' : (projectiveCycleClass Z.over (1 : ℤ)).toAddMonoidHom aZ =
            Singular.homologyMap ℚ 2
              (complexAnalytification.map
                (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))
              ((projectiveCycleClass cn.1.over (1 : ℤ)).toAddMonoidHom aC) := hproj
        have hnat := mixedKroneckerPairing_naturality (K := ℂ)
          (X := TopCat.of (ComplexPoint cn.1.over))
          (Z := TopCat.of (ComplexPoint Z.over))
          (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over)) 2
          (divZ l) ((projectiveCycleClass cn.1.over (1 : ℤ)).toAddMonoidHom aC)
        rw [hdiv l]
        exact hnat.trans (congrArg
          (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z.over)) 2 (divZ l))
          hproj'.symm)
    | zero =>
        change (numericalPairing cn.1.over
            (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)
            (0 : oneCycleGroup cn.1.scheme ⧸
              (⨅ B : InvertibleSheaf cn.1.scheme,
                (oneCyclePairing cn.1.over.hom B).ker)) =
          (numericalPairing Z.over
            (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
            (eCurve (0 : effectiveNumericalCurveClasses cn.1.over.hom)).1
        rw [AddEquiv.map_zero eCurve]
        simp
    | add x y hx hy ihx ihy =>
        have hxE : x ∈ effectiveNumericalCurveClasses cn.1.over.hom := by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact hx
        have hyE : y ∈ effectiveNumericalCurveClasses cn.1.over.hom := by
          rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
          exact hy
        change (numericalPairing cn.1.over
            (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l) (x + y) =
          (numericalPairing Z.over
            (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
            (eCurve (⟨x, hxE⟩ + ⟨y, hyE⟩ : effectiveNumericalCurveClasses cn.1.over.hom)).1
        rw [map_add eCurve]
        change (numericalPairing cn.1.over
            (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l) (x + y) =
          (numericalPairing Z.over
            (TopologicalSpace.dim Z.over.left)).2.choose (divZ l)
            ((eCurve ⟨x, hxE⟩).1 + (eCurve ⟨y, hyE⟩).1)
        rw [map_add ((numericalPairing cn.1.over
              (TopologicalSpace.dim cn.1.over.left)).2.choose (divCn l)),
          map_add ((numericalPairing Z.over
              (TopologicalSpace.dim Z.over.left)).2.choose (divZ l))]
        rw [ihx, ihy]
  have hmain' := hmain γC.1 γC.2
  rw [hmain',
    show (⟨γC.1, γC.2⟩ : effectiveNumericalCurveClasses cn.1.over.hom) = γC from rfl]
  have hγCval : eCurve γC = Multiplicative.toAdd d := by
    rw [hγC]
    exact eCurve.apply_symm_apply _
  rw [hγCval]

end

end HodgeAtoms
