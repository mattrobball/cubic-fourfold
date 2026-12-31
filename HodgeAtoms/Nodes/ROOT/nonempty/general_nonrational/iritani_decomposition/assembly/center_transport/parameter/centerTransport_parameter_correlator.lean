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
/-- The reduced structure constants of the two models of the center agree under the transported
curve-class equivalence. -/
lemma centerTransport_parameter_correlator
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
    (eC : Fin (LZ + 1) → ℕ)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hφrel' : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (φZ i)) :
    let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
        Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
      AddEquiv.toMultiplicative eCurve
    let aZ (i j k : Fin (LZ + 1))
        (c : Multiplicative (effectiveNumericalCurveClasses Z.over.hom))
        (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) : ℂ :=
      if ∀ t, ((eC t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
        bulkCorrelatorCoefficient Z (⇑φZ) eC hφZ i j k (Multiplicative.toAdd c)
          (fun t => if ht : t ≠ 0 ∧ (eC t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
      else 0
    let aCn (i j k : Fin (LZ + 1))
        (c : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom))
        (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) : ℂ :=
      if ∀ t, ((eC t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
        bulkCorrelatorCoefficient cn.1 (⇑φZ') eC hφZ' i j k (Multiplicative.toAdd c)
          (fun t => if ht : t ≠ 0 ∧ (eC t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
      else 0
    (fun (i j k : Fin (LZ + 1))
      (d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom))
      (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) =>
        aCn i j k (ê.symm d) P) = aZ := by
  let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
      Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
    AddEquiv.toMultiplicative eCurve
  let aZ (i j k : Fin (LZ + 1))
      (c : Multiplicative (effectiveNumericalCurveClasses Z.over.hom))
      (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) : ℂ :=
    if ∀ t, ((eC t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
      bulkCorrelatorCoefficient Z (⇑φZ) eC hφZ i j k (Multiplicative.toAdd c)
        (fun t => if ht : t ≠ 0 ∧ (eC t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
    else 0
  let aCn (i j k : Fin (LZ + 1))
      (c : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom))
      (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) : ℂ :=
    if ∀ t, ((eC t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
      bulkCorrelatorCoefficient cn.1 (⇑φZ') eC hφZ' i j k (Multiplicative.toAdd c)
        (fun t => if ht : t ≠ 0 ∧ (eC t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
    else 0
  change (fun (i j k : Fin (LZ + 1))
      (d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom))
      (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) =>
        aCn i j k (ê.symm d) P) = aZ
  funext i j k d P
  dsimp only [aCn, aZ]
  by_cases hcond : ∀ t, ((eC t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1
  · rw [if_pos hcond, if_pos hcond]
    let dZ : effectiveNumericalCurveClasses Z.over.hom := Multiplicative.toAdd d
    let dCn : effectiveNumericalCurveClasses cn.1.over.hom := eCurve.symm dZ
    have htoAdd : Multiplicative.toAdd (ê.symm d) = dCn := rfl
    rw [htoAdd]
    let eTau : (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
        (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint cn.1.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
      DirectSum.lmap (fun r => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (complexAnalytification.map
          (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over)) r).hom)
    have hγ : ∀ t, bulkCorrelatorInsertion cn.1 (⇑φZ') t =
        eTau (bulkCorrelatorInsertion Z (⇑φZ) t) := by
      intro t
      exact bulkCorrelatorInsertion_iso_pullback cn.1 Z eS heS φZ φZ' hφrel' t
    have heCurveExp :
        letI : CompactSpace cn.1.scheme := QuasiCompact.compactSpace_of_compactSpace cn.1.over.hom
        letI : CompactSpace Z.scheme := QuasiCompact.compactSpace_of_compactSpace Z.over.hom
        ∀ (x : cn.1.scheme) (hx : Order.height x = 1),
          ∃ hx' : Order.height (eS.hom.base x) = 1,
            ∀ (hmem : QuotientAddGroup.mk'
              (⨅ L : InvertibleSheaf cn.1.scheme, (oneCyclePairing cn.1.over.hom L).ker)
              ((curveEquivalence cn.1.scheme).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
              effectiveNumericalCurveClasses cn.1.over.hom),
              (eCurve ⟨_, hmem⟩).1 =
                QuotientAddGroup.mk'
                  (⨅ L' : InvertibleSheaf Z.scheme,
                    (oneCyclePairing Z.over.hom L').ker)
                  ((curveEquivalence Z.scheme).symm
                    (Finsupp.single ⟨eS.hom.base x, hx'⟩ 1)) := by
      intro x hx
      exact ⟨(hHeight x).trans hx,
        fun hmem => heCurve x hx ((hHeight x).trans hx) hmem⟩
    have hfun : (fun (m : ℕ) (ℓ : Fin m → Fin (LZ + 1)) =>
        numericalPrimaryCorrelator cn.1 (3 + m) dCn
          (Fin.append ![(bulkCorrelatorInsertion cn.1 (⇑φZ')) i,
              (bulkCorrelatorInsertion cn.1 (⇑φZ')) j,
              (bulkCorrelatorInsertion cn.1 (⇑φZ')) k]
            (fun a => (bulkCorrelatorInsertion cn.1 (⇑φZ')) (ℓ a))))
      = (fun (m : ℕ) (ℓ : Fin m → Fin (LZ + 1)) =>
        numericalPrimaryCorrelator Z (3 + m) dZ
          (Fin.append ![(bulkCorrelatorInsertion Z (⇑φZ)) i,
              (bulkCorrelatorInsertion Z (⇑φZ)) j,
              (bulkCorrelatorInsertion Z (⇑φZ)) k]
            (fun a => (bulkCorrelatorInsertion Z (⇑φZ)) (ℓ a)))) := by
      funext m ℓ
      have htuple :
          (Fin.append ![(bulkCorrelatorInsertion cn.1 (⇑φZ')) i,
              (bulkCorrelatorInsertion cn.1 (⇑φZ')) j,
              (bulkCorrelatorInsertion cn.1 (⇑φZ')) k]
            (fun a => (bulkCorrelatorInsertion cn.1 (⇑φZ')) (ℓ a)))
          = (fun t => eTau (Fin.append ![(bulkCorrelatorInsertion Z (⇑φZ)) i,
              (bulkCorrelatorInsertion Z (⇑φZ)) j,
              (bulkCorrelatorInsertion Z (⇑φZ)) k]
            (fun a => (bulkCorrelatorInsertion Z (⇑φZ)) (ℓ a)) t)) := by
        funext t
        refine Fin.addCases (fun i => ?_) (fun a => ?_) t
        · fin_cases i <;> simp [Fin.append_left, hγ]
        · simp [Fin.append_right, hγ]
      rw [htuple]
      have hnp := numericalPrimaryCorrelator_iso_invariance cn.1 Z eS heS eCurve
        heCurveExp (3 + m) (eCurve.symm dZ)
        (Fin.append ![(bulkCorrelatorInsertion Z (⇑φZ)) i,
            (bulkCorrelatorInsertion Z (⇑φZ)) j,
            (bulkCorrelatorInsertion Z (⇑φZ)) k]
          (fun a => (bulkCorrelatorInsertion Z (⇑φZ)) (ℓ a)))
      dsimp only [dCn, eTau]
      have hnp' := hnp
      rw [show eCurve (eCurve.symm dZ) = dZ from eCurve.apply_symm_apply dZ] at hnp'
      exact hnp' 
    rw [bulkCorrelatorCoefficient.eq_def, bulkCorrelatorCoefficient.eq_def]
    dsimp only
    rw [hfun]
  · rw [if_neg hcond, if_neg hcond]

end

end HodgeAtoms
