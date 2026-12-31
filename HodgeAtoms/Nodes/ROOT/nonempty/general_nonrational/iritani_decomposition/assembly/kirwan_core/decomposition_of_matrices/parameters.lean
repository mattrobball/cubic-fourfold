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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.has_admissible_series.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all.exists_elements.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.actual_structure.api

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

attribute [local irreducible] degreewiseBulkCoordinateCompletion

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

/-- The ramification index, divided by `r - 1`, is the stride: `1` when `r` is even, `2` when `r` is odd. -/
private theorem ramificationIndex_stride (r : ℕ) (hr : 2 ≤ r) {h : 2 ≤ (r : ℤ)} :
    ((ramificationIndex (r : ℤ) h : ℕ) : ℤ) / ((r : ℤ) - 1) = if Even r then 1 else 2 := by
  rw [ramificationIndex_natCast]
  by_cases hE : Even r
  · have hEZ : Even (r : ℤ) := by obtain ⟨k, hk⟩ := hE; exact ⟨k, by omega⟩
    rw [ite_eq_left hEZ, ite_eq_left hE]
    exact Int.ediv_self (by omega)
  · have hEZ : ¬ Even (r : ℤ) := by
      intro ⟨k, hk⟩
      have hkn : k = (k.natAbs : ℤ) := by omega
      have hre : r = k.natAbs + k.natAbs := by omega
      exact hE ⟨k.natAbs, hre⟩
    rw [ite_eq_right hEZ, ite_eq_right hE]
    rw [mul_comm 2 ((r : ℤ) - 1)]
    exact Int.mul_ediv_cancel_left 2 (by omega)

/-- The map on homogeneous components induced by the cochain comparison is the
`complexBettiToTauCeti` equivalence on the second model. -/
private theorem complexBettiToTauCeti_symm_mapRange (T : TopCat.{0})
    (x : ⨁ q : ℕ, ((T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : ModuleCat ℂ) : Type)) :
    DFinsupp.mapRange (fun q y => (cochainModelComparison ℂ T q).inv.hom y) (fun _ => map_zero _) x
      = (complexBettiToTauCeti T).symm x := by
  induction x using DirectSum.induction_on with
  | zero =>
      rw [DFinsupp.mapRange_zero, map_zero]
  | of i b =>
      rw [complexBettiToTauCeti_symm_of_eq, DirectSum.lof_eq_of,
        show DirectSum.of
            (fun q => ((T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : ModuleCat ℂ) : Type))
            i b = DFinsupp.single i b from rfl,
        DFinsupp.mapRange_single]
      rfl
  | add x y hx hy =>
      rw [DFinsupp.mapRange_add _ _ (fun q x y => map_add (cochainModelComparison ℂ T q).inv.hom x y),
        map_add, hx, hy]

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] ordinaryCohomologyPullback
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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

/-- The comparison of total cohomology is compatible with pullback on a degree summand. -/
private theorem center_cohomology_symm_pullback {ιZ : ℕ → Type}
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (s : Σ q, ιZ q) :
    (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
          (bZ s.1 s.2))) =
      DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) s.1
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) s.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) s.1).hom (bZ s.1 s.2))) := by
  rw [ordinaryCohomologyPullback_of, complexBettiToTauCeti_symm_of_eq, DirectSum.lof_eq_of]

set_option cleanup.letToHave false in
/-- The coordinates of the finite slice, evaluated in the completed coefficient algebra, are
admissible points of the base and of the center, for every rational homogeneous basis of the
cohomology of the blowup; and the tautological point of the blowup is admissible. -/
theorem exists_kirwanSlice_admissiblePoints
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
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
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Center[X.over,I])))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)
    {nW : ℕ} (frame : MasterEquivariantFrame X I gKir nW) (one : Fin nW)
    (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr hcodim gKir
      (fun (c : Fin nW ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr hcodim gKir nW frame.basis one frame.degree P)
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (hdτ : ∀ i, db (τIndex i) = Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) i)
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
      frame P one hOne hP bXt V U ΨW) :
    ∃ t : KIdx(ιX,ιZ,r) → 𝔸,
      (
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let eA : 𝔸 → coneBulkCompletedAlgebra tc.2.2.2 := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ
      X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
    ∀ i, eA (t i) ∈ finiteConeBulkCompletion tc.2.2.2 (Finset.univ.map τIndex)) ∧
      (
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let eA : 𝔸 → coneBulkCompletedAlgebra tc.2.2.2 := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ
      X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
    let stride : ℤ := if Even r then 1 else 2
    ∀ (i : KIdx(ιX,ιZ,r)) (c : tc.1) (d : (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1),
      d.val = c.val → ∀ (n : KIdx(ιX,ιZ,r) →₀ ℕ) (m : ℕ) (k : ℤ),
      (∀ j, Odd (db (τIndex j)) → n j ≤ 1) →
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k (coneBulkCoefficient tc.2.2.2 c
          ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (db j)),
            (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (db j))) (eA (t i))) =
        if m = 0 ∧ stride ∣ k then (((U i).coeff d).coeff n).coeff (k / stride) else 0) ∧
      IsAdmissiblePoint X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt)
        (∑ α, (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α) ⊗ₜ[ℂ] b (τIndex α)) ∧
      IsAdmissiblePoint X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt)
        (∑ s : (Σ q, ιX q), (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] t (.inl s)) ∧
      ∀ j : Fin (r - 1), IsAdmissiblePoint X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ)
        (∑ s : (Σ q, ιZ q), (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))) ⊗ₜ[ℂ] t (.inr ⟨s.1, j, s.2⟩)) := by
  subst hg
  have hinv := hS.inverse
  simp only [isAdmissibleCoordinateInverse_iff] at hinv
  have hsub := hS.substitution
  have hmon := (equivariantCurveLattice_independent X I r hr hcodim gKir
      (masterDegenerationGeometryStandard gKir)).2.1
  have hmem (c : (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db).1) :
      c.val ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
        ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ gKir).2.1.1 := by
    have hc : c.val ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.1 :=
      c.property
    rwa [← hmon] at hc
  have hCX : ∀ (i : Σ q, ιX q) (β₀ : (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db).1)
      (β : (equivariantCurveLattice ℂ X.over I r hr hcodim
        ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ gKir).2.1.1),
      β₀.val = β.val → ∀ n k,
      (((U (.inl i)).coeff ⟨β₀.1, hmem β₀⟩).coeff n).coeff k =
        (((U (.inl i)).coeff β).coeff n).coeff k := by
    intro i β₀ β hβ n k
    rw [show β = ⟨β₀.1, hmem β₀⟩ from Subtype.ext hβ.symm]
  have hCZ : ∀ (j : Fin (r - 1)) (i : Σ q, ιZ q) (β₀ : (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db).1)
      (β : (equivariantCurveLattice ℂ X.over I r hr hcodim
        ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ gKir).2.1.1),
      β₀.val = β.val → ∀ n k,
      (((U (.inr ⟨i.1, (j, i.2)⟩)).coeff ⟨β₀.1, hmem β₀⟩).coeff n).coeff k =
        (((U (.inr ⟨i.1, (j, i.2)⟩)).coeff β).coeff n).coeff k := by
    intro j i β₀ β hβ n k
    rw [show β = ⟨β₀.1, hmem β₀⟩ from Subtype.ext hβ.symm]
  have hAdm := iritaniFiniteSlice_hasAdmissibleSeries X I r hr hcodim gKir hKir bX bZ hOneX hOneZ
    nW frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ω τIndex db (by
      intro i
      cases i with
      | inl a => exact hdτ _
      | inr p => obtain ⟨q, l, a⟩ := p; exact hdτ _)
    V (fun i k => by simpa using congrArg (·.coeff k) ((hinv i).1))
    (fun i => (hinv i).2.1)
    (fun i => (hinv i).2.2)
    (fun i => U (.inl i))
    (fun j i => U (.inr ⟨i.1, (j, i.2)⟩))
    (fun i => hsub (.inl i))
    (fun j i => hsub (.inr ⟨i.1, (j, i.2)⟩))
    (fun i c n k => (((U (.inl i)).coeff ⟨c.1, hmem c⟩).coeff n).coeff k)
    (fun j i c n k => (((U (.inr ⟨i.1, (j, i.2)⟩)).coeff ⟨c.1, hmem c⟩).coeff n).coeff k)
    hCX hCZ
  have hactual := (isActualBlowupTargetStructure_iff X I r hr hcodim (masterDegenerationGeometryStandard gKir)
      ω db ℓX hℓX ℓXt hℓXt (grading := grading) (𝒜 := 𝒜) (F := F)).mpr _hstruct
  obtain ⟨tX, tZ, hBulkX, hBulkZ, hPt, hX, hZ⟩ :=
    HasAdmissibleSeries.exists_elements (g := masterDegenerationGeometryStandard gKir)
      (Z := cn.1) (I := I) (eZ := cn.2.1) (X := X) (r := r) (hr := hr) (hcodim := hcodim)
      (ω := ω) (N := cn.2.2.2.2.2.2.1) (hN := ⟨cn.2.2.2.2.2.2.2.1⟩) (db := db)
      τIndex (((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) / ((r : ℤ) - 1))
      (fun k => DFinsupp.mapRange
        (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint (X̃).over)) q).inv.hom x)
        (fun _ => map_zero _) (bXt k))
      (fun i : Σ q, ιX q => DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q))
        i.1 ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) i.1).inv.hom (bX i.1 i.2)))
      (fun i : Σ q, ιZ q => DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q))
        i.1 ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2))))
      (fun i c n k => (((U (.inl i)).coeff ⟨c.1, hmem c⟩).coeff n).coeff k)
      (fun j i c n k => (((U (.inr ⟨i.1, (j, i.2)⟩)).coeff ⟨c.1, hmem c⟩).coeff n).coeff k)
      hAdm
      ℓX hℓX hiX ℓXt hℓXt hiXt
      grading 𝒜 F hactual τA z a Q b
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
      hpres
  have hbX (s : Σ q, ιX q) :=
    (hasBulkSeries_iff
      (blowupLaurent ℂ (r : ℤ))
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db).2.2.2
      τIndex
      (((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) / ((r : ℤ) - 1))
      (fun c n k => (((U (.inl s)).coeff ⟨c.1, hmem c⟩).coeff n).coeff k)
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω
        ℓX hℓX ℓXt hℓXt db)).toAlgEquiv (tX s))).mp (hBulkX s)
  have hbZ (j : Fin (r - 1)) (i : Σ q, ιZ q) :=
    (hasBulkSeries_iff
      (blowupLaurent ℂ (r : ℤ))
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db).2.2.2
      τIndex
      (((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) / ((r : ℤ) - 1))
      (fun c n k => (((U (.inr ⟨i.1, (j, i.2)⟩)).coeff ⟨c.1, hmem c⟩).coeff n).coeff k)
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω
        ℓX hℓX ℓXt hℓXt db)).toAlgEquiv (tZ j i))).mp (hBulkZ j i)
  refine ⟨Sum.elim tX (fun s : Σ q, Fin (r - 1) × ιZ q => tZ s.2.1 ⟨s.1, s.2.2⟩), ?_, ?_, ?_, ?_, ?_⟩

  · intro tc' eA' i
    cases i with
    | inl s =>
        exact (hbX s).1
    | inr s =>
        exact (hbZ s.2.1 ⟨s.1, s.2.2⟩).1
  · intro tc' eA' stride' i c d hd n m k hOdd
    have hstride' : stride' =
        ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) / ((r : ℤ) - 1) :=
      (ramificationIndex_stride r hr (h := by exact_mod_cast hr)).symm
    have hdc : d = ⟨c.1, hmem c⟩ := Subtype.ext hd
    rw [hdc, hstride']
    cases i with
    | inl s =>
        simp only [Sum.elim_inl]
        have hx : eA' (tX s) =
            (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω
              ℓX hℓX ℓXt hℓXt db)).toAlgEquiv (tX s) := rfl
        rw [hx]
        have hprobe := (hbX s).2
        convert hprobe c n m k hOdd using 6
    | inr s =>
        simp only [Sum.elim_inr]
        have hz : eA' (tZ s.2.1 ⟨s.1, s.2.2⟩) =
            (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω
              ℓX hℓX ℓXt hℓXt db)).toAlgEquiv (tZ s.2.1 ⟨s.1, s.2.2⟩) := rfl
        rw [hz]
        have hprobeZ := (hbZ s.2.1 ⟨s.1, s.2.2⟩).2
        convert hprobeZ c n m k hOdd using 6
  · have hsum : (∑ α, (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α)
          ⊗ₜ[ℂ] b (τIndex α))
        = ∑ α, DFinsupp.mapRange
            (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint (X̃).over)) q).inv.hom x)
            (fun _ => map_zero _) (bXt α) ⊗ₜ[ℂ] b (τIndex α) :=
      Finset.sum_congr rfl fun α _ =>
        congrArg (· ⊗ₜ[ℂ] b (τIndex α)) (complexBettiToTauCeti_symm_mapRange
          (TopCat.of (ComplexPoint (X̃).over)) (bXt α)).symm
    rw [hsum]
    exact hPt
  · show IsAdmissiblePoint X cn.1 I cn.2.1 r hr hcodim (masterDegenerationGeometryStandard gKir) ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt)
      (∑ s : Σ q, ιX q, (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] tX s)
    have hsum : (∑ s : Σ q, ιX q, (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
          (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] tX s)
        = ∑ s : Σ q, ιX q,
          DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q)) s.1
            ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) s.1).inv.hom (bX s.1 s.2))
            ⊗ₜ[ℂ] tX s :=
      Finset.sum_congr rfl fun s _ =>
        congrArg (· ⊗ₜ[ℂ] tX s) (by
          rw [complexBettiToTauCeti_symm_of_eq, DirectSum.lof_eq_of])
    rw [hsum]
    exact hX
  · intro j
    show IsAdmissiblePoint X cn.1 I cn.2.1 r hr hcodim (masterDegenerationGeometryStandard gKir) ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ)
      (∑ s : Σ q, ιZ q, (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))) ⊗ₜ[ℂ] tZ j s)
    have hsum : (∑ s : Σ q, ιZ q, (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
              (bZ s.1 s.2))) ⊗ₜ[ℂ] tZ j s)
        = ∑ s : Σ q, ιZ q,
          DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) s.1
            ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) s.1).inv.hom
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) s.1).hom (bZ s.1 s.2)))
            ⊗ₜ[ℂ] tZ j s :=
      Finset.sum_congr rfl fun s _ =>
        congrArg (· ⊗ₜ[ℂ] tZ j s)
          (center_cohomology_symm_pullback (X := X) (I := I) (r := r) (hr := hr)
            (hcodim := hcodim) bZ s)
    rw [hsum]
    exact hZ j

end

end HodgeAtoms
