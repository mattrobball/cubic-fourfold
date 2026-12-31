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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_decomposition
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.of_coefficients
import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series.nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.value_coefficients

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.value.series_values

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open Nodes.«def».proper_numerical_curve_pushforward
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

local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClassT" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

attribute [local irreducible] blowupLaurent coneBulkCoefficient
attribute [local irreducible] masterCenterNormalData CenterLaurentOperatorsPresented

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [inst0 : IsIntegral I.subscheme] [inst1 : Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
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
/-- The decomposition of the finite slice is the value of its reconstruction: the restriction of
the slice series to the curve classes of the base is a reconstruction of the blowup, and `D` takes
its values at the bulk point of the Kirwan basis. -/
theorem IsKirwanSliceDecomposition.exists_isValue
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [inst2 : GradedRing grading]
    [inst3 : SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [inst4 : GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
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
    (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a)
    (hunitψ : ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Center[X.over,I])))
    [inst5 : Fintype (Σ q, ιX q)] [inst6 : Fintype (Σ q, ιZ q)]
    [inst7 : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [inst8 : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (iXt : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ≃ Fin (LXt + 1))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)
    (hmono : StrictMono iXt)
    (hdeg : ∀ i, eXt (iXt i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i)
    (hψXt : ∀ i, DirectSum.congrLinearEquiv (fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint (X̃).over)))).toLinearEquiv) (bXt i) =
      (quantumPoincareBasis (X̃) ψ).1 (iXt i))
    {nW : ℕ} (frame : MasterEquivariantFrame X I gKir nW) (one : Fin nW)
    (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr hcodim gKir
      (fun (c : Fin nW ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr hcodim gKir nW frame.basis one frame.degree P)
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a}) (hτIndex : ∀ i, τIndex i = jXt (iXt i))
    (V U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (hS : IsKirwanSliceSeries X I r hr hcodim gKir ω hKir bX bZ
      (hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      frame P one hOne hP bXt V U ΨW)
    (D : IritaniDecompositionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (t : KIdx(ιX,ιZ,r) → 𝔸) (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (hD : IsKirwanSliceDecomposition X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ bX bZ bXt τIndex U ΨW D t E)
    (hvanish :
      let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db
      let eA : 𝔸 → coneBulkCompletedAlgebra tc.2.2.2 := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ
        X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
      ∀ c : tc.1, c.val.2 ≠ 0 →
        (∀ i mb, coneBulkCoefficient tc.2.2.2 c mb (eA (t i)) = 0) ∧
        ∀ i j mb, coneBulkCoefficient tc.2.2.2 c mb (eA (E i j)) = 0)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (hrec : ∃ curve : effectiveNumericalCurveClasses X.structureMap →
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1,
      (∀ d, (curve d).val = (d.val, 0)) ∧
      ∃ coords Ψ N, IritaniReconstructionInputSeries X I r hr hcodim gKir ampleX ω hKir bX bZ
        (hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        (hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        frame P one hOne hP bXt coords Ψ N ∧
      (∀ i d m k, (((coords i).coeff d).coeff m).coeff k =
        if ((if Even r then 1 else 2 : ℕ) : ℤ) ∣ k then
          (((U i).coeff (curve d)).coeff m).coeff (k / ((if Even r then 1 else 2 : ℕ) : ℤ)) else 0) ∧
      ∀ i j d m k y, ((((Ψ i j).coeff d).coeff m).coeff k).coeff y =
        ((((ΨW i j).coeff (curve d)).coeff m).coeff k).coeff y) :
    ∃ R : KirwanReconstruction X I r hr hcodim gKir hKir ω,
        R.IsValue X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb _hstruct D := by
  have hcm := @IsKirwanSliceDecomposition.coordinate_mem X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  have hco := @IsKirwanSliceDecomposition.coordinate X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  have hmm := @IsKirwanSliceDecomposition.matrix_mem X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  have hma := @IsKirwanSliceDecomposition.matrix X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  have hbase := @IsKirwanSliceDecomposition.base X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  have hcenter := @IsKirwanSliceDecomposition.center X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  have hcomp := @IsKirwanSliceDecomposition.comparison X I inst0 inst1 r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db grading inst2 inst3 𝒜 inst4 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt eXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct ψ hψ hunitψ ιX ιZ bX bZ inst7 inst8 inst5 inst6 bXt τIndex U ΨW D t E hD
  refine hrec.elim fun curve0 hc => ?_
  have hcurve0 := hc.1
  refine hc.2.elim fun coords hs => ?_
  refine hs.elim fun Ψ hn => ?_
  refine hn.elim fun Nmat hdata => ?_
  have hinput := hdata.1
  have hcoordC := hdata.2.1
  have hPsiC := hdata.2.2
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let hA : 𝔸 = coneBulkCompletedAlgebra tc.2.2.2 :=
    blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have hfin : ∀ B : ℝ, {q : tc.1 | tc.2.2.1 q < B}.Finite := by
    intro B
    refine (blowupTargetCompletion_wt_finite X I r hr hcodim g ω db B).subset ?_
    intro q hq
    rw [Set.mem_ofPred_eq] at hq ⊢
    exact le_of_lt hq
  have hcoords_tc := centerLaurentPresentedCoordinatesOn X cn.1 I cn.2.1 r hr hcodim g ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZ eC hφZ hunitZ db jZ hjZ hdZ
    ℓX hℓX ℓXt hℓXt τA z a Q b hpres
  have hnonneg := IsKirwanSliceSeries.comparison_nonneg X I r hr hcodim gKir ω hKir bX bZ
    (hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    frame P one hOne hP bXt V U ΨW hS hXt
  have emb := kirwanCurveEmbedding X I r hr hcodim g gKir curve0 hcurve0
  have hcurveMem := emb.choose
  have hcurve_inj := emb.choose_spec.1
  have hcurve_range := emb.choose_spec.2
  let curve : effectiveNumericalCurveClasses X.structureMap → tc.1 :=
    fun d => ⟨(d.val, 0), hcurveMem d⟩
  have hcurve_val : ∀ d : effectiveNumericalCurveClasses X.structureMap,
      (curve0 d).val = (curve d).val := fun d => hcurve0 d
  have hτ_mono : StrictMono τIndex := by
    intro a₁ a₂ hlt
    rw [hτIndex a₁, hτIndex a₂]
    exact hjXt (hmono hlt)
  let p : KIdx(ιX,ιZ,r) → ZMod 2 :=
    Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2))
  have hparity := kirwanSlice_parity r db τIndex (fun i => by
    rw [hτIndex i, hdegreeXt (iXt i), hdeg i])
  let β : KIdx(ιX,ιZ,r) → 𝔸 := fun i =>
    ∑ α : Fin (LXt + 1), bXt.repr (complexBettiToTauCeti
      (TopCat.of (ComplexPoint (X̃).over)) ((quantumPoincareBasis X̃ ψ).1 α)) i • b (jXt α)
  have hβ : ∀ i, β i = b (τIndex i) :=
    kirwan_bulk_point_eq X I r hr hcodim LXt ψ jXt bXt iXt hψXt τIndex hτIndex b
  let lc : tc.1 → ℤ → ℤ → 𝔸 → ℂ :=
    blowupValueCoefficient r tc.1 tc.2.1 tc.2.2.1 db tc.2.2.2 hA
  have hlc0 := blowupValueCoefficient_eq r tc.1 tc.2.1 tc.2.2.1 db tc.2.2.2 hA
  have specialized := kirwanSlice_series_values r tc.1 tc.1 rfl HEq.rfl
    tc.2.1 tc.2.2.1 db tc.2.2.2 hA (Q₁ := Q) (Q₂ := Q) HEq.rfl
    hcoords_tc ops hfin curve0 curve curve HEq.rfl hcurve_inj p τIndex hτ_mono
    hparity β hβ U ΨW coords Ψ t E
  have cm := specialized hcm
  have coord := cm
    (fun i d => hco i (curve d) (curve0 d) (hcurve_val d))
  have mm := coord hmm
  have mat := mm
    (fun i j d => hma i j (curve d) (curve0 d) (hcurve_val d))
  have hseries := mat
    (hvanish := fun c hc =>
      let hcval : c.val.2 ≠ 0 := fun hc2 => hc (hcurve_range c hc2)
      hvanish c hcval)
    (hnonneg := fun i j d m k y hy => hnonneg i j (curve0 d) m k y hy)
    (hcoordC := hcoordC) (hPsiC := hPsiC) (lc := lc) (hlc := (fun c c' h k ζ v => by
      have hc : c = c' := eq_of_heq h
      subst c'
      exact congrFun (congrFun (congrFun (congrFun hlc0 c) k) ζ) v))
  have htvals := hseries.1
  have hevals := hseries.2
  refine ⟨KirwanReconstruction.mk ampleX ιX ιZ bX bZ
    (hOneX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    (hOneZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    nW frame P one hOne hP bXt hXt coords Ψ Nmat hinput, ?_⟩
  refine ⟨?_⟩
  exact ⟨hcurveMem, t, E, htvals, hevals, hbase, hcenter, hcomp⟩

end

end HodgeAtoms
