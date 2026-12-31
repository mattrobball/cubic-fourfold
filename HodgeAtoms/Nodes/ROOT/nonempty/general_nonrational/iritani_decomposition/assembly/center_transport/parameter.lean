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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.parameter.centerTransport_parameter_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.parameter.centerTransport_parameter_curveMonomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.parameter.centerTransport_parameter_correlator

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
/-- A parameter of the standard center is a parameter of the center `Z` with the same coordinates and
the product carried along the isomorphism. -/
theorem exists_centerTransport_parameter
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (hAZ' : IsAmple cn.1.scheme ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hunitZ' : φZ' 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y)
    (p : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ'
        LZ φZ' eC hφZ' hunitZ' jZ hjZ.injective hdZ)) :
    ∃ q : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ),
      (∀ l, q.1.1 l = p.1.1 l) ∧
      ∀ x y, q.1.2 x y = ε.lTensor 𝔸 (p.1.2 ((ε.lTensor 𝔸).symm x) ((ε.lTensor 𝔸).symm y)) := by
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
  -- The isomorphism between the standard center `cn.1` and `Z`.
  let isoZ : Z.over ≅ cn.1.over := eZ ≪≫ cn.2.1.symm
  let eS : cn.1.scheme ≅ Z.scheme :=
    { hom := isoZ.inv.left
      inv := isoZ.hom.left
      hom_inv_id := by
        rw [← Over.comp_left, isoZ.inv_hom_id, Over.id_left]; rfl
      inv_hom_id := by
        rw [← Over.comp_left, isoZ.hom_inv_id, Over.id_left]; rfl }
  have heS : eS.hom ≫ Z.over.hom = cn.1.over.hom := Over.w isoZ.inv
  haveI : IsIso eS.hom := ⟨eS.inv, eS.hom_inv_id, eS.inv_hom_id⟩
  haveI : IsIso eS.inv := ⟨eS.hom, eS.inv_hom_id, eS.hom_inv_id⟩
  haveI : QuasiCompact eS.hom := quasiCompact_of_isIso eS.hom
  haveI : eS.hom.IsOver (Spec (CommRingCat.of ℂ)) :=
    (Scheme.Hom.isOver_iff (Spec (CommRingCat.of ℂ))).mpr (by
      show eS.hom ≫ Z.over.hom = cn.1.over.hom
      exact heS)
  -- The specialization preorder isomorphism and its effect on heights.
  let hOrderIso : cn.1.scheme ≃o Z.scheme :=
    { toEquiv := eS.hom.homeomorph.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : eS.hom.homeomorph b ⤳ eS.hom.homeomorph a := h
          have h'' := h'.map eS.hom.homeomorph.symm.continuous
          rwa [eS.hom.homeomorph.symm_apply_apply,
            eS.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map eS.hom.homeomorph.continuous⟩ }
  have hHeight : ∀ x : cn.1.scheme, Order.height (eS.hom.base x) = Order.height x :=
    fun x => Order.height_orderIso hOrderIso x
  letI : CompactSpace cn.1.scheme :=
    QuasiCompact.compactSpace_of_compactSpace cn.1.over.hom
  letI : CompactSpace Z.scheme :=
    QuasiCompact.compactSpace_of_compactSpace Z.over.hom
  -- The effective curve classes are transported along the equivalence.
  obtain ⟨eCurve, heCurve, hEnergy, -⟩ := effectiveNumericalCurveClasses_novikovIso
    cn.1.over.hom Z.over.hom eS heS ℂ
  let ê : Multiplicative (effectiveNumericalCurveClasses cn.1.over.hom) ≃*
      Multiplicative (effectiveNumericalCurveClasses Z.over.hom) :=
    AddEquiv.toMultiplicative eCurve
  -- The analytic map comparison: the scheme isomorphism induces the same map as the
  -- composite of the center identifications.
  have hTopEq : complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over) =
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)) := rfl
  have hφrel' : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (φZ i) := by
    intro i
    rw [hφrel i, hTopEq]
    rfl
  have hres : ∀ x : cn.1.scheme, eS.hom.residueDegree x = 1 := by
    intro x
    have h1 : (eS.hom ≫ eS.inv).residueDegree x =
        eS.inv.residueDegree (eS.hom.base x) * eS.hom.residueDegree x :=
      AlgebraicGeometry.Scheme.Hom.residueDegree_comp eS.hom eS.inv x
    rw [eS.hom_inv_id, Scheme.Hom.residueDegree_id] at h1
    have h2 : eS.hom.residueDegree x * eS.inv.residueDegree (eS.hom.base x) = 1 := by
      rw [Nat.mul_comm]; exact h1.symm
    exact Nat.dvd_one.mp ⟨eS.inv.residueDegree (eS.hom.base x), h2.symm⟩
  -- The canonical divisor classes, pairings, curve coefficients and reduced structure
  -- constants appearing in `admissibleSubstitution` on the two models of the center.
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
  -- The pairings agree under the curve-class equivalence.
  have hpairEq : (fun (l : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) = 2})
      (d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom)) =>
        pairCn l (ê.symm d)) = pairZ :=
    centerTransport_parameter_pairing (X := X) (Z := Z) (I := I)
      (r := r) (hr := hr) (hcodim := hcodim)
      (LZ := LZ) (eS := eS) (heS := heS) (eCurve := eCurve)
      (heCurve := heCurve) (hHeight := hHeight) (hres := hres)
      (φZ := φZ) (eC := eC) (φZ' := φZ') (hφrel' := hφrel')
  have hCurve : ∀ (L : InvertibleSheaf Z.over.left)
      (c : effectiveNumericalCurveClasses cn.1.over.hom),
      energyOnEffectiveNumericalClasses Z.over.hom L (eCurve c) =
        energyOnEffectiveNumericalClasses cn.1.over.hom
          ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj L) c := by
    intro L c
    have h := hEnergy L c
    have heSleft : eS.hom = (cn.2.1.hom ≫ eZ.inv).left := by
      show (eZ ≪≫ cn.2.1.symm).inv.left = (cn.2.1.hom ≫ eZ.inv).left
      rw [Iso.trans_inv, Iso.symm_inv]
    rw [heSleft] at h
    exact h
  -- The curve coefficients agree on curve monomials.
  have hcYEq : (fun d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom) =>
      cYCn (ê.symm d)) = cYZ :=
    centerTransport_parameter_curveMonomial (X := X) (Z := Z) (I := I)
      (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
      (g := g) (ω := ω) (N := N) (hN := hN)
      (ℓX := ℓX) (hℓX := hℓX) (ℓXt := ℓXt) (hℓXt := hℓXt) (db := db)
      (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ)
      (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ)
      (hAZ' := hAZ') (φZ' := φZ') (hφZ' := hφZ') (hunitZ' := hunitZ')
      (hφrel := hφrel) (eCurve := eCurve) (hCurve := hCurve)
  -- The reduced structure constants agree under the curve-class equivalence.
  have haEq : (fun (i j k : Fin (LZ + 1))
      (d : Multiplicative (effectiveNumericalCurveClasses Z.over.hom))
      (P : {l : Fin (LZ + 1) // l ≠ 0 ∧ (eC l : ℤ) ≠ 2} → ℕ) =>
        aCn i j k (ê.symm d) P) = aZ :=
    centerTransport_parameter_correlator (X := X) (Z := Z) (I := I)
      (r := r) (hr := hr) (hcodim := hcodim)
      (LZ := LZ) (eS := eS) (heS := heS) (eCurve := eCurve)
      (heCurve := heCurve) (hHeight := hHeight) (eC := eC)
      (φZ := φZ) (hφZ := hφZ) (φZ' := φZ') (hφZ' := hφZ')
      (hφrel' := hφrel')
  -- Take the parameter data of the standard center and transport its product.
  obtain ⟨parityPieces, parityDecomposition, pairingExtension, hCs, vCs, uCs', expV, cEval, hAdm⟩ :=
    p.2
  letI := parityDecomposition
  letI : FiniteDimensional ℂ Hℂ[cn.1] := Module.Finite.of_basis (quantumPoincareBasis cn.1 φZ').1
  letI : FiniteDimensional ℂ Hℂ[Z] := Module.Finite.of_basis (quantumPoincareBasis Z φZ).1
  rw [admissibleSubstitution.eq_def] at hAdm
  obtain ⟨hBlow, hfil⟩ := hAdm
  letI :=
    HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.submoduleDecomposition_map
      ε parityPieces
  let E' := ε.lTensor 𝔸
  let inv' := E'.symm.toLinearMap.toAddMonoidHom
  let star' := ((p.1.2.comp inv').compl₂ inv').compr₂ E'.toLinearMap.toAddMonoidHom
  have hφ : ∀ i, (quantumPoincareBasis Z φZ).1 i = ε ((quantumPoincareBasis cn.1 φZ').1 i) := by
    intro i
    have hQP := quantumPoincareBasis_iso_pullback cn.1 Z eS heS φZ φZ' hφrel'
    have hlin : ∀ y, DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
        (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) y =
        ε.symm y := by
      intro y
      rw [hε y, hTopEq]
      rfl
    have h1 := (hQP i).trans (hlin ((quantumPoincareBasis Z φZ).1 i))
    rw [h1, LinearEquiv.apply_symm_apply]
  have hdual := quantumPoincareBasis_iso_pairing_dual cn.1 Z eS heS φZ φZ' hφrel'
  have hlin : ∀ y, DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) y =
      ε.symm y := by
    intro y
    rw [hε y, hTopEq]
    rfl
  have hB : ∀ x y,
      (quantumPoincareBasis Z φZ).2.2 (ε x) (ε y) = (quantumPoincareBasis cn.1 φZ').2.2 x y := by
    intro x y
    have hx : DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
        (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (ε x) = x := by
      have h := hlin (ε x)
      rwa [LinearEquiv.symm_apply_apply] at h
    have hy : DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
        (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (ε y) = y := by
      have h := hlin (ε y)
      rwa [LinearEquiv.symm_apply_apply] at h
    have hh := hdual.1 (ε x) (ε y)
    have h6 : (quantumPoincareBasis cn.1 φZ').2.2
        (DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
          (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (ε x))
        (DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
          (complexAnalytification.map (Over.homMk eS.hom heS : cn.1.over ⟶ Z.over))) (ε y)) =
        (quantumPoincareBasis cn.1 φZ').2.2 x y := by
      rw [hx, hy]
    exact hh.symm.trans h6
  have hDual : ∀ i,
      (quantumPoincareBasis Z φZ).2.1 i = ε ((quantumPoincareBasis cn.1 φZ').2.1 i) := by
    intro i
    have h2 := (hdual.2 i).trans (hlin ((quantumPoincareBasis Z φZ).2.1 i))
    rw [h2, LinearEquiv.apply_symm_apply]
  have hfilZ0 :=
    HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.filteredActualQuantumCoefficientSubstitution_transport_linearEquiv
      grading 𝒜 parityPieces F ε (quantumPoincareBasis cn.1 φZ').1 (quantumPoincareBasis Z φZ).1 hφ
      0 (fun j => (eC j : ℤ)) (quantumPoincareBasis cn.1 φZ').2.2 (quantumPoincareBasis Z φZ).2.2 hB
      ((quantumPoincareBasis cn.1 φZ').2.1) ((quantumPoincareBasis Z φZ).2.1) hDual
      pairingExtension p.1.2 ê pairCn cYCn aCn p.1.1 hCs vCs uCs' expV cEval hfil
  rw [hpairEq, hcYEq, haEq] at hfilZ0
  refine ⟨⟨(p.1.1, star'),
      ⟨fun p => (parityPieces p).map ε.toLinearMap,
        HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.submoduleDecomposition_map
          ε parityPieces,
        (pairingExtension.comp inv').compl₂ inv', hCs, vCs, uCs', fun d => expV (ê.symm d), cEval, ?_⟩⟩,
    fun l => rfl, fun x y => rfl⟩
  rw [admissibleSubstitution.eq_def]
  refine ⟨hBlow, ?_⟩
  exact hfilZ0

end

end HodgeAtoms