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
/-- The curve-monomial coefficient maps of the two models of the center agree under the
transported curve-class equivalence. -/
lemma centerTransport_parameter_curveMonomial
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (hAZ' : IsAmple cn.1.scheme ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hunitZ' : φZ' 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (eCurve : effectiveNumericalCurveClasses cn.1.over.hom ≃+
      effectiveNumericalCurveClasses Z.over.hom)
    (hCurve : ∀ (L : InvertibleSheaf Z.over.left)
        (c : effectiveNumericalCurveClasses cn.1.over.hom),
        energyOnEffectiveNumericalClasses Z.over.hom L (eCurve c) =
          energyOnEffectiveNumericalClasses cn.1.over.hom
            ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj L) c) :
    let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
        Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
      AddEquiv.toMultiplicative eCurve
    let cYZ (c : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) : 𝔸 :=
      centerCoefficientExtensionHom X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
        db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
        (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eC hφZ hunitZ (Multiplicative.toAdd c))
    let cYCn (c : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom)) : 𝔸 :=
      centerCoefficientExtensionHom X cn.1 I cn.2.1 r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
        ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ'
        hunitZ' db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
        (actualZBulkCurveMonomial cn.1 ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ)
          hAZ' LZ φZ' eC hφZ' hunitZ' (Multiplicative.toAdd c))
    (fun d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom) =>
      cYCn (ê.symm d)) = cYZ := by
  let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
      Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
    AddEquiv.toMultiplicative eCurve
  let cYZ (c : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) : 𝔸 :=
    centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
      (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eC hφZ hunitZ (Multiplicative.toAdd c))
  let cYCn (c : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom)) : 𝔸 :=
    centerCoefficientExtensionHom X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
      ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ'
      hunitZ' db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
      (actualZBulkCurveMonomial cn.1 ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ)
        hAZ' LZ φZ' eC hφZ' hunitZ' (Multiplicative.toAdd c))
  change (fun d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom) =>
      cYCn (ê.symm d)) = cYZ
  funext d
  dsimp only [cYCn, cYZ]
  have hsymm : Multiplicative.toAdd (ê.symm d) = eCurve.symm (Multiplicative.toAdd d) := rfl
  rw [hsymm]
  have hT := centerCoefficientExtensionHom_curveMonomial_centerTransport
    (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (g := g) (ω := ω) (N := N) (hN := hN) (ℓX := ℓX) (hℓX := hℓX)
    (ℓXt := ℓXt) (hℓXt := hℓXt) (db := db)
    (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ)
    (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ)
    (hAZ' := hAZ') (φZ' := φZ') (hφZ' := hφZ') (hunitZ' := hunitZ')
    (hφrel := hφrel) (eCurve := eCurve) (hCurve := hCurve)
    (c := eCurve.symm (Multiplicative.toAdd d))
  have hT' := hT
  rw [eCurve.apply_symm_apply] at hT'
  exact hT'

end

end HodgeAtoms
